//! The Memento filter.
//!
//! # Layout
//!
//! The filter is a Rank-and-Select Quotient Filter (RSQF) whose slots hold
//! *keepsake boxes*. A key is split into a `prefix` (high bits) and a
//! `memento` (low `r` bits). The prefix is hashed; the low `Q` hash bits are
//! the *quotient* (canonical slot), the next `f` bits the *fingerprint*.
//!
//! Every slot is `W = f + 1 + r` bits: an `(f + 1)`-bit fingerprint *field*
//! above an `r`-bit memento. A field stores a variable-length fingerprint
//! InfiniFilter-style: `field = (bits << 1 | 1) << age`, where `age` counts the
//! expansions the entry has survived and `bits` are its `f - age` remaining
//! fingerprint bits. A field is therefore never zero, and a zero field marks a
//! slot that continues the keepsake box before it.
//!
//! A keepsake box with field `phi` and sorted mementos `m_1 <= ... <= m_k` is:
//!
//! * `k = 1`: `[phi | m_1]`
//! * `k = 2`, `m_1 < m_2`: `[phi | m_1] [0 | m_2]`
//! * otherwise: `[phi | m_k] [0 | m_1]` followed by a *tail*: a stream of
//!   `r`-bit cells packed across the following slots, holding the count
//!   `k - 2` and then `m_2 .. m_{k-1}` in order. The count is written as
//!   digits in base `B = 2^r - 1`: a cell equal to `B` means "add `B` and
//!   continue", any smaller cell is the final digit.
//!
//! Boxes of a run are ordered by `phi`; runs are laid out as in an RSQF
//! (no wrap-around: the table has spare slots past `2^Q`). Unused slots and
//! unused tail bits are zero, so the whole table is a canonical function of
//! the multiset of `(quotient, field, memento)` entries it stores. The Lean
//! model in `lean/` defines that function and proves that lookups decode it.

use crate::bits::{
    copy_bits, get_bits, mask, move_bits, next_set_bit, select64, set_bits, zero_bits,
};
use std::collections::HashMap;
use std::fmt;
use std::ops::{Bound, RangeBounds};

/// Marker in the compact offset array: the real value lives in `big_offsets`.
const BIG_OFFSET: u16 = u16::MAX;
/// Smallest table: one block of 64 canonical slots.
const MIN_QBITS: u32 = 6;
/// Slot arrays at least this large (in bytes) are assumed not to be cache
/// resident; see `MementoFilter::eager`.
const EAGER_THRESHOLD_BYTES: usize = 4 << 20;
/// Default hash seed.
const DEFAULT_SEED: u64 = 0x9E37_79B9_7F4A_7C15;

/// 64-bit finalizer of MurmurHash3: a bijective mixer with full avalanche.
#[inline(always)]
pub fn mix64(mut x: u64) -> u64 {
    x ^= x >> 33;
    x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
    x ^= x >> 33;
    x = x.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    x ^= x >> 33;
    x
}

/// Errors reported by [`MementoFilter`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// The requested parameters are out of range; the message says which.
    InvalidParameters(&'static str),
    /// There is no room for the entry and the filter could not (or was told
    /// not to) expand.
    Full,
    /// Expansion would need a fingerprint bit from an entry that has none
    /// left. Entries lose one bit per expansion they survive, so a filter can
    /// grow by at most `2^fingerprint_bits` relative to its oldest entry.
    FingerprintExhausted,
    /// Expansion would need more than the 64 hash bits available.
    QuotientLimit,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::InvalidParameters(msg) => write!(f, "invalid parameters: {msg}"),
            Error::Full => f.write_str("filter is full"),
            Error::FingerprintExhausted => {
                f.write_str("cannot expand: an entry has no fingerprint bits left")
            }
            Error::QuotientLimit => f.write_str("cannot expand: hash bits exhausted"),
        }
    }
}

impl std::error::Error for Error {}

/// Configures and creates a [`MementoFilter`].
///
/// ```
/// use memento_filter::MementoFilter;
///
/// let mut filter = MementoFilter::builder()
///     .capacity(10_000)
///     .memento_bits(8) // ranges up to 256 keys long touch at most two partitions
///     .fingerprint_bits(12)
///     .build()
///     .unwrap();
/// filter.insert(42).unwrap();
/// assert!(filter.may_contain_range(40, 50));
/// ```
#[derive(Debug, Clone)]
pub struct Builder {
    capacity: usize,
    quotient_bits: Option<u32>,
    fingerprint_bits: u32,
    memento_bits: u32,
    seed: u64,
    auto_expand: bool,
    max_load_factor: f64,
    max_range_probes: u64,
}

impl Default for Builder {
    fn default() -> Self {
        Builder {
            capacity: 1024,
            quotient_bits: None,
            fingerprint_bits: 10,
            memento_bits: 8,
            seed: DEFAULT_SEED,
            auto_expand: true,
            max_load_factor: 0.95,
            max_range_probes: 256,
        }
    }
}

impl Builder {
    /// Number of keys the filter should hold before it needs to expand.
    pub fn capacity(mut self, keys: usize) -> Self {
        self.capacity = keys;
        self
    }

    /// Sets the table size directly to `2^bits` canonical slots, overriding
    /// [`capacity`](Self::capacity).
    pub fn quotient_bits(mut self, bits: u32) -> Self {
        self.quotient_bits = Some(bits);
        self
    }

    /// Fingerprint length of freshly inserted entries, in bits. The false
    /// positive rate of a probe is roughly `load / 2^fingerprint_bits`.
    pub fn fingerprint_bits(mut self, bits: u32) -> Self {
        self.fingerprint_bits = bits;
        self
    }

    /// Number of low key bits stored verbatim (the memento). Keys sharing the
    /// remaining high bits form one partition; a range query of length up to
    /// `2^memento_bits` touches at most two partitions.
    pub fn memento_bits(mut self, bits: u32) -> Self {
        self.memento_bits = bits;
        self
    }

    /// Seed of the prefix hash.
    pub fn seed(mut self, seed: u64) -> Self {
        self.seed = seed;
        self
    }

    /// Whether [`MementoFilter::insert`] doubles the table when the load
    /// factor is reached (default: `true`).
    pub fn auto_expand(mut self, yes: bool) -> Self {
        self.auto_expand = yes;
        self
    }

    /// Fraction of canonical slots in use that triggers automatic expansion
    /// (default: `0.95`).
    pub fn max_load_factor(mut self, load: f64) -> Self {
        self.max_load_factor = load;
        self
    }

    /// Upper bound on the number of partitions a single range query probes.
    /// Queries spanning more partitions conservatively answer `true` for a
    /// non-empty filter (default: `256`).
    pub fn max_range_probes(mut self, probes: u64) -> Self {
        self.max_range_probes = probes;
        self
    }

    /// Creates the filter.
    pub fn build(self) -> Result<MementoFilter, Error> {
        if !(self.max_load_factor > 0.0 && self.max_load_factor <= 1.0) {
            return Err(Error::InvalidParameters(
                "max_load_factor must be in (0, 1]",
            ));
        }
        let qbits = match self.quotient_bits {
            Some(q) => q,
            None => {
                let want = (self.capacity as f64 / self.max_load_factor).ceil();
                let mut q = MIN_QBITS;
                while q < 63 && ((1u64 << q) as f64) < want {
                    q += 1;
                }
                q
            }
        };
        let cfg = Config {
            r: self.memento_bits,
            f: self.fingerprint_bits,
            seed: self.seed,
            auto_expand: self.auto_expand,
            max_load: self.max_load_factor,
            max_range_probes: self.max_range_probes,
        };
        MementoFilter::alloc(cfg, qbits)
    }
}

#[derive(Debug, Clone, Copy)]
struct Config {
    r: u32,
    f: u32,
    seed: u64,
    auto_expand: bool,
    max_load: f64,
    max_range_probes: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Single,
    Pair,
    Multi,
}

/// A parsed keepsake box.
#[derive(Debug, Clone, Copy)]
struct BoxInfo {
    /// First slot of the box.
    pos: usize,
    /// Fingerprint field.
    phi: u64,
    kind: Kind,
    /// Number of slots.
    len: usize,
    /// Memento of the first slot (`Multi`: the maximum).
    a: u64,
    /// Memento of the second slot (`Pair`: the larger one; `Multi`: the minimum).
    b: u64,
    /// `Multi`: number of mementos in the tail (`k - 2`).
    count: usize,
    /// `Multi`: number of count digits at the start of the tail.
    nd: usize,
}

/// A dynamic range filter over `u64` keys.
///
/// The filter answers "may the set contain a key in `[lo, hi]`?" with no
/// false negatives. False positives arise only when the hashed *prefix* of a
/// queried key collides with that of a stored key, so the false positive rate
/// does not depend on how keys or queries are distributed.
///
/// See the [crate documentation](crate) for an overview and
/// [`Builder`] for the parameters.
#[derive(Clone)]
pub struct MementoFilter {
    /// Memento bits.
    r: u32,
    /// Fingerprint bits of a fresh entry.
    f: u32,
    /// Slot width: `f + 1 + r`.
    w: u32,
    /// Quotient bits.
    qbits: u32,
    seed: u64,
    mmask: u64,
    fpmask: u64,
    fieldmask: u64,
    /// Canonical slots: `2^qbits`.
    nslots: usize,
    /// Physical slots, a multiple of 64.
    xnslots: usize,
    nblocks: usize,
    /// Two words per block: occupied bits, run-end bits. One padding block.
    meta: Vec<u64>,
    /// Per block: number of leading slots used by runs of earlier blocks.
    offsets: Vec<u16>,
    big_offsets: HashMap<usize, usize>,
    /// Bit-packed slots, `w` bits each, plus one padding word.
    slots: Vec<u64>,
    /// Slots in use.
    used: usize,
    /// Keys stored (counting duplicates).
    len: usize,
    auto_expand: bool,
    /// Set once automatic expansion failed; avoids rescanning on every insert.
    expand_blocked: bool,
    /// For tables too large for the cache: touch the canonical slot of a
    /// quotient before its metadata is examined, so that the cache misses on
    /// the two arrays overlap instead of following one another.
    eager: bool,
    max_load: f64,
    expand_at: usize,
    max_range_probes: u64,
    scratch_ms: Vec<u64>,
    scratch_slots: Vec<u64>,
    scratch_empties: Vec<usize>,
}

impl fmt::Debug for MementoFilter {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MementoFilter")
            .field("len", &self.len)
            .field("slots_used", &self.used)
            .field("quotient_bits", &self.qbits)
            .field("fingerprint_bits", &self.f)
            .field("memento_bits", &self.r)
            .finish()
    }
}

impl MementoFilter {
    /// Returns a [`Builder`] with default parameters.
    pub fn builder() -> Builder {
        Builder::default()
    }

    /// Creates a filter for about `capacity` keys with the given fingerprint
    /// and memento sizes; other parameters take their defaults.
    pub fn new(capacity: usize, fingerprint_bits: u32, memento_bits: u32) -> Result<Self, Error> {
        Builder::default()
            .capacity(capacity)
            .fingerprint_bits(fingerprint_bits)
            .memento_bits(memento_bits)
            .build()
    }

    fn alloc(cfg: Config, qbits: u32) -> Result<Self, Error> {
        if cfg.r < 1 {
            return Err(Error::InvalidParameters("memento_bits must be at least 1"));
        }
        if cfg.f < 1 {
            return Err(Error::InvalidParameters(
                "fingerprint_bits must be at least 1",
            ));
        }
        if cfg.r.saturating_add(cfg.f).saturating_add(1) > 64 {
            return Err(Error::InvalidParameters(
                "memento_bits + fingerprint_bits + 1 must not exceed 64",
            ));
        }
        if qbits < MIN_QBITS {
            return Err(Error::InvalidParameters("quotient_bits must be at least 6"));
        }
        if qbits.saturating_add(cfg.f) > 64 {
            return Err(Error::InvalidParameters(
                "quotient_bits + fingerprint_bits must not exceed 64",
            ));
        }
        let too_big = Error::InvalidParameters("table size does not fit in memory");
        if qbits >= usize::BITS - 2 {
            return Err(too_big);
        }
        let w = cfg.f + 1 + cfg.r;
        let nslots = 1usize << qbits;
        // Spare slots past the canonical range, as in the CQF: runs near the
        // end of the table spill here instead of wrapping around.
        let extra = (10 * (nslots as f64).sqrt() as usize).max(64);
        let xnslots = nslots.checked_add(extra + 63).ok_or(too_big)? & !63;
        let nblocks = xnslots / 64;
        let slot_words = xnslots
            .checked_mul(w as usize)
            .ok_or(too_big)?
            .div_ceil(64)
            .checked_add(1)
            .ok_or(too_big)?;
        Ok(MementoFilter {
            r: cfg.r,
            f: cfg.f,
            w,
            qbits,
            seed: cfg.seed,
            mmask: mask(cfg.r),
            fpmask: mask(cfg.f),
            fieldmask: mask(cfg.f + 1),
            nslots,
            xnslots,
            nblocks,
            meta: vec![0; 2 * (nblocks + 1)],
            offsets: vec![0; nblocks + 1],
            big_offsets: HashMap::new(),
            slots: vec![0; slot_words],
            used: 0,
            len: 0,
            auto_expand: cfg.auto_expand,
            expand_blocked: false,
            eager: slot_words * 8 >= EAGER_THRESHOLD_BYTES,
            max_load: cfg.max_load,
            expand_at: ((nslots as f64) * cfg.max_load) as usize,
            max_range_probes: cfg.max_range_probes,
            scratch_ms: Vec::new(),
            scratch_slots: Vec::new(),
            scratch_empties: Vec::new(),
        })
    }

    fn config(&self) -> Config {
        Config {
            r: self.r,
            f: self.f,
            seed: self.seed,
            auto_expand: self.auto_expand,
            max_load: self.max_load,
            max_range_probes: self.max_range_probes,
        }
    }

    // ------------------------------------------------------------------
    // Accessors
    // ------------------------------------------------------------------

    /// Number of keys stored, counting duplicates.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Whether the filter holds no keys.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Number of canonical slots (`2^quotient_bits`).
    pub fn capacity(&self) -> usize {
        self.nslots
    }

    /// Number of slots currently in use.
    pub fn slots_used(&self) -> usize {
        self.used
    }

    /// Slots in use divided by the number of canonical slots.
    pub fn load_factor(&self) -> f64 {
        self.used as f64 / self.nslots as f64
    }

    /// Current number of quotient bits.
    pub fn quotient_bits(&self) -> u32 {
        self.qbits
    }

    /// Fingerprint bits of a freshly inserted entry.
    pub fn fingerprint_bits(&self) -> u32 {
        self.f
    }

    /// Memento bits.
    pub fn memento_bits(&self) -> u32 {
        self.r
    }

    /// Heap memory used by the filter's tables, in bytes.
    pub fn memory_usage(&self) -> usize {
        self.meta.len() * 8 + self.offsets.len() * 2 + self.slots.len() * 8
    }

    #[inline(always)]
    fn slot(&self, i: usize) -> u64 {
        get_bits::<1, 0>(&self.slots, i * self.w as usize, self.w)
    }

    #[inline(always)]
    fn set_slot(&mut self, i: usize, v: u64) {
        set_bits::<1, 0>(&mut self.slots, i * self.w as usize, self.w, v)
    }

    #[inline(always)]
    fn is_occupied(&self, q: usize) -> bool {
        (self.meta[(q >> 6) * 2] >> (q & 63)) & 1 == 1
    }

    #[inline(always)]
    fn set_occupied(&mut self, q: usize) {
        self.meta[(q >> 6) * 2] |= 1 << (q & 63);
    }

    #[inline(always)]
    fn clear_occupied(&mut self, q: usize) {
        self.meta[(q >> 6) * 2] &= !(1 << (q & 63));
    }

    #[inline(always)]
    fn set_runend(&mut self, i: usize) {
        self.meta[(i >> 6) * 2 + 1] |= 1 << (i & 63);
    }

    #[inline(always)]
    fn clear_runend(&mut self, i: usize) {
        self.meta[(i >> 6) * 2 + 1] &= !(1 << (i & 63));
    }

    #[inline(always)]
    fn offset(&self, b: usize) -> usize {
        let o = self.offsets[b];
        if o != BIG_OFFSET {
            o as usize
        } else {
            self.big_offset(b)
        }
    }

    #[cold]
    fn big_offset(&self, b: usize) -> usize {
        self.big_offsets[&b]
    }

    fn set_offset(&mut self, b: usize, v: usize) {
        if v < BIG_OFFSET as usize {
            if self.offsets[b] == BIG_OFFSET {
                self.big_offsets.remove(&b);
            }
            self.offsets[b] = v as u16;
        } else {
            self.offsets[b] = BIG_OFFSET;
            self.big_offsets.insert(b, v);
        }
    }

    #[inline]
    fn inc_offset(&mut self, b: usize) {
        let o = self.offsets[b];
        if o < BIG_OFFSET - 1 {
            self.offsets[b] = o + 1;
        } else {
            let v = self.offset(b) + 1;
            self.set_offset(b, v);
        }
    }

    /// In a table too large for the cache, starts loading the canonical slot
    /// of `q` so that it arrives while the metadata of `q` is being examined.
    #[inline(always)]
    fn touch(&self, q: usize) {
        if self.eager {
            std::hint::black_box(self.slot(q));
        }
    }

    /// Quotient and fresh fingerprint field of a prefix.
    #[inline(always)]
    fn locate(&self, prefix: u64) -> (usize, u64) {
        let h = mix64(prefix ^ self.seed);
        let q = (h & (self.nslots as u64 - 1)) as usize;
        let phi = (((h >> self.qbits) & self.fpmask) << 1) | 1;
        (q, phi)
    }

    /// Whether a stored field `phi` is a (possibly shortened) fingerprint of
    /// the fresh field `qf`.
    #[inline(always)]
    fn fp_matches(&self, qf: u64, phi: u64) -> bool {
        (qf.wrapping_shl(phi.trailing_zeros()) & self.fieldmask) == phi
    }

    // ------------------------------------------------------------------
    // Rank / select navigation
    // ------------------------------------------------------------------

    /// Returns `max(64 * block(x), E)` where `E` is the exclusive end of the
    /// last run whose quotient is `<= x` (0 if there is none). In particular
    /// the result is `> x` iff slot `x` is used by such a run, and for an
    /// occupied quotient `x` it is the exclusive end of its run.
    #[inline]
    fn runs_end(&self, x: usize) -> usize {
        let b = x >> 6;
        let i = (x & 63) as u32;
        let base = (b << 6) + self.offset(b);
        let rank = (self.meta[b * 2] & (u64::MAX >> (63 - i))).count_ones();
        if rank == 0 {
            return base;
        }
        self.select_runend(base, rank - 1) + 1
    }

    /// Position of the `k`-th (0-based) run-end bit at or after `base`.
    #[inline]
    fn select_runend(&self, base: usize, mut k: u32) -> usize {
        let mut wi = base >> 6;
        let mut word = self.meta[wi * 2 + 1] & (u64::MAX << (base & 63));
        loop {
            let c = word.count_ones();
            if k < c {
                return (wi << 6) + select64(word, k) as usize;
            }
            k -= c;
            wi += 1;
            word = self.meta[wi * 2 + 1];
        }
    }

    /// `[start, end)` of the run of an occupied quotient.
    #[inline]
    fn run_bounds(&self, q: usize) -> (usize, usize) {
        let end = self.runs_end(q);
        debug_assert!(end > q);
        // The run starts right after the last run-end bit in `[q, end - 1)`,
        // or at `q` if there is none.
        let span = end - 1 - q;
        if span > 64 {
            return (
                if q == 0 {
                    0
                } else {
                    q.max(self.runs_end(q - 1))
                },
                end,
            );
        }
        let keep = if span == 64 {
            u64::MAX
        } else {
            (1u64 << span) - 1
        };
        let bits = get_bits::<2, 1>(&self.meta, q, 64) & keep;
        (q + (64 - bits.leading_zeros() as usize), end)
    }

    /// A lower bound on the number of slots, starting at `x`, that are used
    /// by runs whose quotient is `<= x` (`inclusive`) or `< x` (otherwise).
    /// It is zero exactly when there is no such slot, i.e. when no such run
    /// reaches slot `x`.
    ///
    /// Unlike [`runs_end`](Self::runs_end) this needs no `select`: every run
    /// that has started but not ended before `x` owns at least one slot from
    /// `x` on, and those runs are counted with two popcounts. (This is the
    /// offset lower bound of the counting quotient filter.)
    #[inline]
    fn pending(&self, x: usize, inclusive: bool) -> usize {
        let b = x >> 6;
        let i = x & 63;
        let off = self.offset(b);
        let upto = if inclusive {
            u64::MAX >> (63 - i)
        } else {
            (1u64 << i) - 1
        };
        let started = (self.meta[b * 2] & upto).count_ones() as usize;
        if off > i {
            // Still inside the slots spilled over from earlier blocks.
            return off - i + started;
        }
        let ended = ((self.meta[b * 2 + 1] & ((1u64 << i) - 1)) >> off).count_ones() as usize;
        started - ended
    }

    /// First unused slot at or after `x`.
    fn find_first_empty(&self, mut x: usize) -> Option<usize> {
        while x < self.xnslots {
            let t = self.pending(x, true);
            if t == 0 {
                return Some(x);
            }
            x += t;
        }
        None
    }

    // ------------------------------------------------------------------
    // Keepsake boxes
    // ------------------------------------------------------------------

    /// Slots needed for a tail of `ncells` cells.
    #[inline(always)]
    fn tail_slots(&self, ncells: usize) -> usize {
        (ncells * self.r as usize).div_ceil(self.w as usize)
    }

    #[inline(always)]
    fn cell(&self, tail_bit: usize, i: usize) -> u64 {
        get_bits::<1, 0>(&self.slots, tail_bit + i * self.r as usize, self.r)
    }

    #[inline(always)]
    fn set_cell(&mut self, tail_bit: usize, i: usize, v: u64) {
        set_bits::<1, 0>(&mut self.slots, tail_bit + i * self.r as usize, self.r, v)
    }

    /// Reads the count stored at the start of the tail beginning at slot
    /// `tail_slot`; returns `(count, number_of_digits)`.
    #[inline]
    fn read_count(&self, tail_slot: usize) -> (usize, usize) {
        let base = tail_slot * self.w as usize;
        let big = self.mmask;
        let mut c = 0usize;
        let mut i = 0usize;
        loop {
            let d = self.cell(base, i);
            i += 1;
            if d == big {
                c += big as usize;
            } else {
                return (c + d as usize, i);
            }
        }
    }

    /// Parses the box starting at `pos` in a run ending (exclusively) at `run_end`.
    #[inline]
    fn parse_box(&self, pos: usize, run_end: usize) -> BoxInfo {
        let s0 = self.slot(pos);
        let phi = s0 >> self.r;
        let a = s0 & self.mmask;
        if pos + 1 < run_end {
            let s1 = self.slot(pos + 1);
            if s1 <= self.mmask {
                if a < s1 {
                    return BoxInfo {
                        pos,
                        phi,
                        kind: Kind::Pair,
                        len: 2,
                        a,
                        b: s1,
                        count: 0,
                        nd: 0,
                    };
                }
                let (count, nd) = self.read_count(pos + 2);
                let len = 2 + self.tail_slots(nd + count);
                return BoxInfo {
                    pos,
                    phi,
                    kind: Kind::Multi,
                    len,
                    a,
                    b: s1,
                    count,
                    nd,
                };
            }
        }
        BoxInfo {
            pos,
            phi,
            kind: Kind::Single,
            len: 1,
            a,
            b: 0,
            count: 0,
            nd: 0,
        }
    }

    /// Index of the first tail memento `>= m` (in `0..=count`).
    #[inline]
    fn tail_lower_bound(&self, tail_bit: usize, nd: usize, count: usize, m: u64) -> usize {
        let mut lo = 0;
        let mut hi = count;
        while lo < hi {
            let mid = (lo + hi) / 2;
            if self.cell(tail_bit, nd + mid) < m {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        lo
    }

    fn box_contains(&self, bx: &BoxInfo, m: u64) -> bool {
        match bx.kind {
            Kind::Single => bx.a == m,
            Kind::Pair => bx.a == m || bx.b == m,
            Kind::Multi => {
                if m == bx.a || m == bx.b {
                    return true;
                }
                if m < bx.b || m > bx.a {
                    return false;
                }
                let tb = (bx.pos + 2) * self.w as usize;
                let i = self.tail_lower_bound(tb, bx.nd, bx.count, m);
                i < bx.count && self.cell(tb, bx.nd + i) == m
            }
        }
    }

    /// Appends the mementos of `bx`, in ascending order, to `out`.
    fn decode_box(&self, bx: &BoxInfo, out: &mut Vec<u64>) {
        match bx.kind {
            Kind::Single => out.push(bx.a),
            Kind::Pair => {
                out.push(bx.a);
                out.push(bx.b);
            }
            Kind::Multi => {
                out.push(bx.b);
                let tb = (bx.pos + 2) * self.w as usize;
                for i in 0..bx.count {
                    out.push(self.cell(tb, bx.nd + i));
                }
                out.push(bx.a);
            }
        }
    }

    /// Appends the slot encoding of a box with field `phi` and the non-empty
    /// ascending memento list `ms` to `out`.
    fn encode_box(&self, phi: u64, ms: &[u64], out: &mut Vec<u64>) {
        let r = self.r;
        let k = ms.len();
        debug_assert!(k >= 1);
        if k == 1 {
            out.push((phi << r) | ms[0]);
            return;
        }
        if k == 2 && ms[0] < ms[1] {
            out.push((phi << r) | ms[0]);
            out.push(ms[1]);
            return;
        }
        out.push((phi << r) | ms[k - 1]);
        out.push(ms[0]);
        // Tail: count digits, then the middle mementos, as a stream of r-bit cells.
        let w = self.w;
        let wmask = mask(w);
        let big = self.mmask;
        let mut acc: u128 = 0;
        let mut nbits: u32 = 0;
        let mut push_cell = |cell: u64, out: &mut Vec<u64>| {
            acc |= (cell as u128) << nbits;
            nbits += r;
            while nbits >= w {
                out.push((acc as u64) & wmask);
                acc >>= w;
                nbits -= w;
            }
        };
        let mut c = (k - 2) as u64;
        while c >= big {
            push_cell(big, out);
            c -= big;
        }
        push_cell(c, out);
        for &m in &ms[1..k - 1] {
            push_cell(m, out);
        }
        if nbits > 0 {
            out.push(acc as u64);
        }
    }

    // ------------------------------------------------------------------
    // Queries
    // ------------------------------------------------------------------

    /// Whether the filter may contain `key`. Never returns `false` for a key
    /// that is present.
    #[inline]
    pub fn may_contain(&self, key: u64) -> bool {
        let m = key & self.mmask;
        self.probe(key >> self.r, m, m)
    }

    /// Whether the filter may contain a key in the inclusive range
    /// `[lo, hi]`. Never returns `false` if such a key is present; returns
    /// `false` when `lo > hi`.
    ///
    /// Ranges no longer than `2^memento_bits` take at most two probes. Longer
    /// ranges take one probe per partition they touch, up to
    /// [`Builder::max_range_probes`]; beyond that the answer is `true`
    /// whenever the filter is non-empty.
    #[inline]
    pub fn may_contain_range(&self, lo: u64, hi: u64) -> bool {
        if lo > hi {
            return false;
        }
        let r = self.r;
        let mmask = self.mmask;
        let p_lo = lo >> r;
        let p_hi = hi >> r;
        if p_lo == p_hi {
            return self.probe(p_lo, lo & mmask, hi & mmask);
        }
        if p_hi - p_lo >= self.max_range_probes {
            return self.len != 0;
        }
        if self.probe(p_lo, lo & mmask, mmask) || self.probe(p_hi, 0, hi & mmask) {
            return true;
        }
        let mut p = p_lo + 1;
        while p < p_hi {
            if self.probe(p, 0, mmask) {
                return true;
            }
            p += 1;
        }
        false
    }

    /// [`may_contain_range`](Self::may_contain_range) for any range syntax,
    /// e.g. `filter.may_contain_in(10..20)`.
    pub fn may_contain_in<R: RangeBounds<u64>>(&self, range: R) -> bool {
        let lo = match range.start_bound() {
            Bound::Included(&x) => x,
            Bound::Excluded(&x) => match x.checked_add(1) {
                Some(v) => v,
                None => return false,
            },
            Bound::Unbounded => 0,
        };
        let hi = match range.end_bound() {
            Bound::Included(&x) => x,
            Bound::Excluded(&x) => match x.checked_sub(1) {
                Some(v) => v,
                None => return false,
            },
            Bound::Unbounded => u64::MAX,
        };
        self.may_contain_range(lo, hi)
    }

    /// Whether some box matching `prefix` holds a memento in `[lo, hi]`.
    #[inline]
    fn probe(&self, prefix: u64, lo: u64, hi: u64) -> bool {
        let h = mix64(prefix ^ self.seed);
        let q = (h & (self.nslots as u64 - 1)) as usize;
        if (self.meta[(q >> 6) * 2] >> (q & 63)) & 1 == 0 {
            return false;
        }
        // The run almost always starts in the cache line of slot `q`. The
        // processor reaches this point speculatively while the metadata is
        // still loading, so in a large table the two cache misses overlap.
        self.touch(q);
        let qf = (((h >> self.qbits) & self.fpmask) << 1) | 1;
        self.probe_run(q, qf, lo, hi)
    }

    fn probe_run(&self, q: usize, qf: u64, lo: u64, hi: u64) -> bool {
        let (start, end) = self.run_bounds(q);
        let r = self.r;
        let mmask = self.mmask;
        let mut pos = start;
        let mut s0 = self.slot(pos);
        loop {
            let phi = s0 >> r;
            let m0 = s0 & mmask;
            let matches = self.fp_matches(qf, phi);
            let next = pos + 1;
            if next >= end {
                return matches && lo <= m0 && m0 <= hi;
            }
            let s1 = self.slot(next);
            if s1 > mmask {
                // The next slot starts another box, so this one is a singleton.
                if matches && lo <= m0 && m0 <= hi {
                    return true;
                }
                pos = next;
                s0 = s1;
                continue;
            }
            if m0 < s1 {
                if matches && ((lo <= m0 && m0 <= hi) || (lo <= s1 && s1 <= hi)) {
                    return true;
                }
                pos += 2;
            } else {
                // m0 is the maximum, s1 the minimum.
                let (count, nd) = self.read_count(pos + 2);
                if matches && lo <= m0 && s1 <= hi {
                    if lo <= s1 || m0 <= hi {
                        return true;
                    }
                    // min < lo <= hi < max: consult the sorted tail.
                    let tb = (pos + 2) * self.w as usize;
                    let i = self.tail_lower_bound(tb, nd, count, lo);
                    if i < count && self.cell(tb, nd + i) <= hi {
                        return true;
                    }
                }
                pos += 2 + self.tail_slots(nd + count);
            }
            if pos >= end {
                return false;
            }
            s0 = self.slot(pos);
        }
    }

    // ------------------------------------------------------------------
    // Insertion
    // ------------------------------------------------------------------

    /// Inserts `key`. Duplicates are counted, so a key inserted twice must be
    /// removed twice.
    ///
    /// Returns [`Error::Full`] if there is no room and the filter cannot
    /// expand; the filter is unchanged in that case.
    pub fn insert(&mut self, key: u64) -> Result<(), Error> {
        if self.auto_expand && self.used >= self.expand_at && !self.expand_blocked {
            // Best effort: reaching an expansion limit is not an insertion failure.
            if self.expand().is_err() {
                self.expand_blocked = true;
            }
        }
        let prefix = key >> self.r;
        let m = key & self.mmask;
        let (q, phi) = self.locate(prefix);
        self.touch(q);
        match self.insert_entry(q, phi, m) {
            Err(Error::Full) if self.auto_expand && !self.expand_blocked => {
                if self.expand().is_err() {
                    self.expand_blocked = true;
                    return Err(Error::Full);
                }
                let (q, phi) = self.locate(prefix);
                self.insert_entry(q, phi, m)
            }
            other => other,
        }
    }

    fn insert_entry(&mut self, q: usize, phi: u64, m: u64) -> Result<(), Error> {
        let r = self.r;
        if !self.is_occupied(q) {
            // New run, placed after every run of a smaller quotient.
            let pos = q.max(self.runs_end(q));
            self.open_gap(q, pos, 1)?;
            self.set_slot(pos, (phi << r) | m);
            self.set_runend(pos);
            self.set_occupied(q);
            self.len += 1;
            return Ok(());
        }
        let (start, end) = self.run_bounds(q);
        let mut pos = start;
        while pos < end {
            let bx = self.parse_box(pos, end);
            if bx.phi == phi {
                self.box_add(q, end, &bx, m)?;
                self.len += 1;
                return Ok(());
            }
            if bx.phi > phi {
                break;
            }
            pos += bx.len;
        }
        // New singleton box at `pos`, keeping the run ordered by field.
        self.open_gap(q, pos, 1)?;
        self.set_slot(pos, (phi << r) | m);
        if pos == end {
            self.clear_runend(end - 1);
            self.set_runend(end);
        }
        self.len += 1;
        Ok(())
    }

    /// Adds memento `m` to an existing box of quotient `q`.
    fn box_add(&mut self, q: usize, run_end: usize, bx: &BoxInfo, m: u64) -> Result<(), Error> {
        match bx.kind {
            Kind::Single if m != bx.a => {
                let (lo, hi) = if m < bx.a { (m, bx.a) } else { (bx.a, m) };
                self.open_gap(q, bx.pos + 1, 1)?;
                self.set_slot(bx.pos, (bx.phi << self.r) | lo);
                self.set_slot(bx.pos + 1, hi);
                if bx.pos + 1 == run_end {
                    self.clear_runend(run_end - 1);
                    self.set_runend(run_end);
                }
                Ok(())
            }
            Kind::Multi => self.multi_add(q, run_end, bx, m),
            _ => self.box_add_rewrite(q, run_end, bx, m),
        }
    }

    /// Generic path: decode the box, insert, re-encode.
    fn box_add_rewrite(
        &mut self,
        q: usize,
        run_end: usize,
        bx: &BoxInfo,
        m: u64,
    ) -> Result<(), Error> {
        let mut ms = std::mem::take(&mut self.scratch_ms);
        let mut out = std::mem::take(&mut self.scratch_slots);
        ms.clear();
        out.clear();
        self.decode_box(bx, &mut ms);
        let at = ms.partition_point(|&x| x <= m);
        ms.insert(at, m);
        self.encode_box(bx.phi, &ms, &mut out);
        let delta = out.len() - bx.len;
        let res = if delta > 0 {
            self.open_gap(q, bx.pos + bx.len, delta)
        } else {
            Ok(())
        };
        if res.is_ok() {
            for (i, &v) in out.iter().enumerate() {
                self.set_slot(bx.pos + i, v);
            }
            if delta > 0 && bx.pos + bx.len == run_end {
                self.clear_runend(run_end - 1);
                self.set_runend(run_end + delta - 1);
            }
        }
        self.scratch_ms = ms;
        self.scratch_slots = out;
        res
    }

    /// Adds `m` to a `Multi` box in place, shifting only the cells behind it.
    fn multi_add(&mut self, q: usize, run_end: usize, bx: &BoxInfo, m: u64) -> Result<(), Error> {
        let r = self.r as usize;
        let w = self.w as usize;
        let big = self.mmask as usize;
        let (c, nd) = (bx.count, bx.nd);
        let new_c = c + 1;
        let new_nd = new_c / big + 1;
        let old_tail = bx.len - 2;
        let new_tail = self.tail_slots(new_nd + new_c);
        let delta = new_tail - old_tail;
        if delta > 0 {
            let at = bx.pos + bx.len;
            self.open_gap(q, at, delta)?;
            zero_bits::<1, 0>(&mut self.slots, at * w, delta * w);
            if at == run_end {
                self.clear_runend(run_end - 1);
                self.set_runend(run_end + delta - 1);
            }
        }
        let tb = (bx.pos + 2) * w;
        // Which value enters the tail, and where.
        let (v, idx) = if m < bx.b {
            self.set_slot(bx.pos + 1, m);
            (bx.b, 0)
        } else if m > bx.a {
            self.set_slot(bx.pos, (bx.phi << self.r) | m);
            (bx.a, c)
        } else {
            (m, self.tail_lower_bound(tb, nd, c, m))
        };
        // Update the count; it gains a digit whenever it reaches a multiple of `big`.
        if new_nd > nd {
            move_bits::<1, 0>(&mut self.slots, tb + nd * r, tb + (nd + 1) * r, c * r);
            self.set_cell(tb, nd - 1, big as u64);
            self.set_cell(tb, nd, 0);
        } else {
            self.set_cell(tb, nd - 1, (new_c % big) as u64);
        }
        let at = tb + (new_nd + idx) * r;
        move_bits::<1, 0>(&mut self.slots, at, at + r, (c - idx) * r);
        self.set_cell(tb, new_nd + idx, v);
        Ok(())
    }

    /// Makes room for `t` slots at `pos`, which must lie in (or directly
    /// after) the run of quotient `q`, or be the position of a new run for an
    /// unoccupied `q`. Everything from `pos` up to the `t`-th following empty
    /// slot moves right. Run-end bits inside the gap are cleared; block
    /// offsets and the used-slot count are updated. On failure nothing changes.
    fn open_gap(&mut self, q: usize, pos: usize, t: usize) -> Result<(), Error> {
        let w = self.w as usize;
        if t == 1 {
            let e = self.find_first_empty(pos).ok_or(Error::Full)?;
            if e > pos {
                move_bits::<1, 0>(&mut self.slots, pos * w, (pos + 1) * w, (e - pos) * w);
                move_bits::<2, 1>(&mut self.meta, pos, pos + 1, e - pos);
                self.clear_runend(pos);
            }
            for b in (q >> 6) + 1..=(e >> 6) {
                self.inc_offset(b);
            }
            self.used += 1;
            return Ok(());
        }
        let mut empties = std::mem::take(&mut self.scratch_empties);
        empties.clear();
        let mut x = pos;
        for _ in 0..t {
            match self.find_first_empty(x) {
                Some(e) => {
                    empties.push(e);
                    x = e + 1;
                }
                None => {
                    self.scratch_empties = empties;
                    return Err(Error::Full);
                }
            }
        }
        // The stretch ending at the j-th empty slot absorbs the t - j empties
        // at and after it. Move the last stretch first.
        for j in (0..t).rev() {
            let seg_start = if j == 0 { pos } else { empties[j - 1] + 1 };
            let seg_end = empties[j];
            let shift = t - j;
            if seg_end > seg_start {
                let n = seg_end - seg_start;
                move_bits::<1, 0>(
                    &mut self.slots,
                    seg_start * w,
                    (seg_start + shift) * w,
                    n * w,
                );
                move_bits::<2, 1>(&mut self.meta, seg_start, seg_start + shift, n);
            }
        }
        zero_bits::<2, 1>(&mut self.meta, pos, t);
        // Block b gains one leading spill slot per consumed empty at or past its start.
        for &e in &empties {
            for b in (q >> 6) + 1..=(e >> 6) {
                self.inc_offset(b);
            }
        }
        self.used += t;
        self.scratch_empties = empties;
        Ok(())
    }

    // ------------------------------------------------------------------
    // Deletion
    // ------------------------------------------------------------------

    /// Removes one occurrence of `key` and returns whether an entry was
    /// removed.
    ///
    /// Only remove keys that are present: like every fingerprint-based
    /// filter, removing a key that was never inserted may instead remove a
    /// colliding entry and cause false negatives for the key it stood for.
    pub fn remove(&mut self, key: u64) -> bool {
        let m = key & self.mmask;
        let (q, qf) = self.locate(key >> self.r);
        if !self.is_occupied(q) {
            return false;
        }
        self.touch(q);
        let (start, end) = self.run_bounds(q);
        // Among matching boxes that hold `m`, take the one with the longest
        // fingerprint. This keeps every remaining key covered by an entry.
        let mut best: Option<BoxInfo> = None;
        let mut pos = start;
        while pos < end {
            let bx = self.parse_box(pos, end);
            if self.fp_matches(qf, bx.phi)
                && best.is_none_or(|b| bx.phi.trailing_zeros() < b.phi.trailing_zeros())
                && self.box_contains(&bx, m)
            {
                best = Some(bx);
            }
            pos += bx.len;
        }
        let Some(bx) = best else {
            return false;
        };
        self.box_remove(q, start, end, &bx, m);
        self.len -= 1;
        true
    }

    fn box_remove(&mut self, q: usize, start: usize, end: usize, bx: &BoxInfo, m: u64) {
        match bx.kind {
            Kind::Single => self.close_gap(q, start, end, bx.pos, 1),
            Kind::Pair => {
                let keep = if m == bx.a { bx.b } else { bx.a };
                self.set_slot(bx.pos, (bx.phi << self.r) | keep);
                self.close_gap(q, start, end, bx.pos + 1, 1);
            }
            Kind::Multi if bx.count >= 2 => self.multi_remove(q, start, end, bx, m),
            Kind::Multi => {
                let mut ms = std::mem::take(&mut self.scratch_ms);
                let mut out = std::mem::take(&mut self.scratch_slots);
                ms.clear();
                out.clear();
                self.decode_box(bx, &mut ms);
                let at = ms.partition_point(|&x| x < m);
                debug_assert!(ms[at] == m);
                ms.remove(at);
                self.encode_box(bx.phi, &ms, &mut out);
                for (i, &v) in out.iter().enumerate() {
                    self.set_slot(bx.pos + i, v);
                }
                let delta = bx.len - out.len();
                if delta > 0 {
                    self.close_gap(q, start, end, bx.pos + out.len(), delta);
                }
                self.scratch_ms = ms;
                self.scratch_slots = out;
            }
        }
    }

    /// Removes `m` from a `Multi` box that stays `Multi` (`count >= 2`).
    fn multi_remove(&mut self, q: usize, start: usize, end: usize, bx: &BoxInfo, m: u64) {
        let r = self.r as usize;
        let w = self.w as usize;
        let big = self.mmask as usize;
        let (c, nd) = (bx.count, bx.nd);
        let tb = (bx.pos + 2) * w;
        // Which tail cell leaves, and what replaces a removed extreme.
        let idx = if m == bx.b {
            let new_min = self.cell(tb, nd);
            self.set_slot(bx.pos + 1, new_min);
            0
        } else if m == bx.a {
            let new_max = self.cell(tb, nd + c - 1);
            self.set_slot(bx.pos, (bx.phi << self.r) | new_max);
            c - 1
        } else {
            let i = self.tail_lower_bound(tb, nd, c, m);
            debug_assert!(i < c && self.cell(tb, nd + i) == m);
            i
        };
        let at = tb + (nd + idx) * r;
        move_bits::<1, 0>(&mut self.slots, at + r, at, (c - 1 - idx) * r);
        self.set_cell(tb, nd + c - 1, 0);
        let new_c = c - 1;
        let new_nd = new_c / big + 1;
        if new_nd < nd {
            // The count loses its final (zero) digit.
            move_bits::<1, 0>(&mut self.slots, tb + nd * r, tb + (nd - 1) * r, new_c * r);
            self.set_cell(tb, nd - 1 + new_c, 0);
            self.set_cell(tb, nd - 2, (big - 1) as u64);
        } else {
            self.set_cell(tb, nd - 1, (new_c % big) as u64);
        }
        let old_tail = bx.len - 2;
        let new_tail = self.tail_slots(new_nd + new_c);
        if new_tail < old_tail {
            self.close_gap(q, start, end, bx.pos + 2 + new_tail, old_tail - new_tail);
        }
    }

    /// Removes the `t` slots at `[p, p + t)` from the run `[start, end)` of
    /// quotient `q`, pulling the rest of the cluster back towards its
    /// canonical position.
    fn close_gap(&mut self, q: usize, start: usize, end: usize, p: usize, t: usize) {
        debug_assert!(t >= 1 && start <= p && p + t <= end);
        for i in 0..t {
            self.remove_slot(q, start, end - i, p);
        }
    }

    /// Removes slot `p` from the run `[start, end)` of quotient `q`. This is
    /// the exact inverse of inserting one slot at `p`: everything up to the
    /// next slot that is free or starts a run at its canonical position moves
    /// left by one.
    fn remove_slot(&mut self, q: usize, start: usize, end: usize, p: usize) {
        let w = self.w as usize;
        // `stop`: first slot at or after `end` that is not displaced, i.e. no
        // run of a smaller quotient reaches it.
        let mut stop = end;
        while stop < self.xnslots {
            let t = self.pending(stop, false);
            if t == 0 {
                break;
            }
            stop += t;
        }
        let stop = stop.min(self.xnslots);
        let n = stop - 1 - p;
        move_bits::<1, 0>(&mut self.slots, (p + 1) * w, p * w, n * w);
        zero_bits::<1, 0>(&mut self.slots, (stop - 1) * w, w);
        move_bits::<2, 1>(&mut self.meta, p + 1, p, n);
        self.clear_runend(stop - 1);
        if p == end - 1 {
            // The run lost its last slot, and with it its run-end bit.
            if p > start {
                self.set_runend(p - 1);
            } else {
                self.clear_occupied(q);
            }
        }
        for b in (q >> 6) + 1..=((stop - 1) >> 6) {
            let o = self.offset(b) - 1;
            self.set_offset(b, o);
        }
        self.used -= 1;
    }

    // ------------------------------------------------------------------
    // Expansion
    // ------------------------------------------------------------------

    /// Doubles the number of canonical slots. Every entry moves one
    /// fingerprint bit into its quotient, so entries keep their identity but
    /// their fingerprints shorten by one bit; entries inserted afterwards get
    /// full-length fingerprints again.
    ///
    /// Fails, leaving the filter unchanged, with
    /// [`Error::FingerprintExhausted`] if some entry has no fingerprint bit
    /// left, or [`Error::QuotientLimit`] if the hash has no bits left.
    pub fn expand(&mut self) -> Result<(), Error> {
        if self.qbits + self.f >= 64 {
            return Err(Error::QuotientLimit);
        }
        let mut nf =
            Self::alloc(self.config(), self.qbits + 1).map_err(|_| Error::QuotientLimit)?;
        let r = self.r;
        let w = self.w as usize;
        let mut boxes: Vec<(u64, usize, usize)> = Vec::new();
        let mut cursor = 0usize;
        // Entries whose lowest fingerprint bit is 0 stay at their quotient,
        // the others move up by `nslots`; one pass over the old table each.
        for pass in 0..2u64 {
            for (q, start, end) in self.runs() {
                boxes.clear();
                let mut pos = start;
                while pos < end {
                    let bx = self.parse_box(pos, end);
                    let age = bx.phi.trailing_zeros();
                    if age >= self.f {
                        return Err(Error::FingerprintExhausted);
                    }
                    let bits = bx.phi >> (age + 1);
                    if bits & 1 == pass {
                        let phi = ((bits >> 1) << (age + 2)) | (1 << (age + 1));
                        boxes.push((phi, pos, bx.len));
                    }
                    pos += bx.len;
                }
                if boxes.is_empty() {
                    continue;
                }
                boxes.sort_unstable_by_key(|b| b.0);
                let nq = q | ((pass as usize) << self.qbits);
                let run_start = nq.max(cursor);
                let total: usize = boxes.iter().map(|b| b.2).sum();
                if run_start + total > nf.xnslots {
                    return Err(Error::Full);
                }
                let mut p = run_start;
                for &(phi, pos, len) in &boxes {
                    let head = self.slot(pos);
                    nf.set_slot(p, (phi << r) | (head & self.mmask));
                    copy_bits(
                        &self.slots,
                        (pos + 1) * w,
                        &mut nf.slots,
                        (p + 1) * w,
                        (len - 1) * w,
                    );
                    p += len;
                }
                nf.set_occupied(nq);
                nf.set_runend(p - 1);
                nf.used += total;
                cursor = p;
            }
        }
        nf.len = self.len;
        nf.rebuild_offsets();
        nf.scratch_ms = std::mem::take(&mut self.scratch_ms);
        nf.scratch_slots = std::mem::take(&mut self.scratch_slots);
        nf.scratch_empties = std::mem::take(&mut self.scratch_empties);
        *self = nf;
        Ok(())
    }

    /// Recomputes every block offset from the occupied and run-end bitmaps.
    fn rebuild_offsets(&mut self) {
        self.big_offsets.clear();
        self.offsets[0] = 0;
        for b in 1..self.nblocks {
            let e = self.runs_end((b << 6) - 1);
            self.offsets[b] = 0;
            self.set_offset(b, e.saturating_sub(b << 6));
        }
    }

    /// Iterates over `(quotient, start, end)` of every run, in table order.
    fn runs(&self) -> Runs<'_> {
        Runs {
            filter: self,
            next_q: 0,
            cursor: 0,
        }
    }

    // ------------------------------------------------------------------
    // Introspection (tests and the Lean differential harness)
    // ------------------------------------------------------------------

    /// Raw view of the table: occupied quotients, run-end positions and the
    /// slot values up to the last slot in use.
    #[doc(hidden)]
    pub fn dump(&self) -> Dump {
        let mut occupieds = Vec::new();
        let mut from = 0;
        while let Some(q) = next_set_bit::<2, 0>(&self.meta, from, self.nslots) {
            occupieds.push(q);
            from = q + 1;
        }
        let mut runends = Vec::new();
        let mut from = 0;
        while let Some(i) = next_set_bit::<2, 1>(&self.meta, from, self.xnslots) {
            runends.push(i);
            from = i + 1;
        }
        let mut n = self.xnslots;
        while n > 0 && self.slot(n - 1) == 0 && !runends.last().is_some_and(|&e| e >= n - 1) {
            n -= 1;
        }
        let slots = (0..n).map(|i| self.slot(i)).collect();
        Dump {
            quotient_bits: self.qbits,
            occupieds,
            runends,
            slots,
        }
    }

    /// Exhaustively checks the structural invariants of the table. Intended
    /// for tests; cost is linear in the table size.
    #[doc(hidden)]
    pub fn check_invariants(&self) -> Result<(), String> {
        let w = self.w as usize;
        let mut cursor = 0usize;
        let mut used = 0usize;
        let mut len = 0usize;
        let mut nruns = 0usize;
        let mut ms = Vec::new();
        let mut enc = Vec::new();
        let mut expected_offsets = vec![0usize; self.nblocks];
        let mut next_block = 1usize;
        for (q, start, end) in self.runs() {
            nruns += 1;
            // Blocks starting at or before q see only earlier runs.
            while next_block < self.nblocks && (next_block << 6) <= q {
                expected_offsets[next_block] = cursor.saturating_sub(next_block << 6);
                next_block += 1;
            }
            if start != q.max(cursor) {
                return Err(format!(
                    "run {q}: starts at {start}, expected {}",
                    q.max(cursor)
                ));
            }
            if end > self.xnslots {
                return Err(format!("run {q}: ends past the table"));
            }
            for i in cursor..start {
                if self.slot(i) != 0 {
                    return Err(format!("free slot {i} is not zero"));
                }
            }
            if let Some(i) = next_set_bit::<2, 1>(&self.meta, cursor, end - 1) {
                return Err(format!(
                    "stray run-end bit at {i} (run {q} is {start}..{end})"
                ));
            }
            if self.run_bounds(q) != (start, end) {
                return Err(format!(
                    "run {q}: run_bounds {:?} != {:?}",
                    self.run_bounds(q),
                    (start, end)
                ));
            }
            let mut pos = start;
            let mut prev_phi = 0;
            while pos < end {
                let bx = self.parse_box(pos, end);
                if bx.phi == 0 || bx.phi > self.fieldmask {
                    return Err(format!("run {q}: bad field {:#x} at {pos}", bx.phi));
                }
                if bx.phi <= prev_phi {
                    return Err(format!("run {q}: fields not increasing at {pos}"));
                }
                prev_phi = bx.phi;
                if pos + bx.len > end {
                    return Err(format!("run {q}: box at {pos} overruns the run"));
                }
                ms.clear();
                enc.clear();
                self.decode_box(&bx, &mut ms);
                if ms.windows(2).any(|p| p[0] > p[1]) {
                    return Err(format!("run {q}: box at {pos} is not sorted: {ms:?}"));
                }
                self.encode_box(bx.phi, &ms, &mut enc);
                let got: Vec<u64> = (pos..pos + bx.len).map(|i| self.slot(i)).collect();
                if got != enc {
                    return Err(format!(
                        "run {q}: box at {pos} is not canonical: {got:x?} vs {enc:x?}"
                    ));
                }
                len += ms.len();
                pos += bx.len;
            }
            used += end - start;
            cursor = end;
        }
        while next_block < self.nblocks {
            expected_offsets[next_block] = cursor.saturating_sub(next_block << 6);
            next_block += 1;
        }
        for i in cursor..self.xnslots {
            if self.slot(i) != 0 {
                return Err(format!("free slot {i} is not zero"));
            }
        }
        if let Some(i) = next_set_bit::<2, 1>(&self.meta, cursor, self.xnslots) {
            return Err(format!("stray run-end bit at {i}"));
        }
        if let Some(i) = next_set_bit::<2, 0>(&self.meta, self.nslots, self.xnslots) {
            return Err(format!("occupied bit {i} outside the canonical range"));
        }
        let tail_bits = self.xnslots * w;
        if tail_bits & 63 != 0 && self.slots[tail_bits >> 6] >> (tail_bits & 63) != 0 {
            return Err("garbage after the last slot".into());
        }
        if self.slots[self.slots.len() - 1] != 0 && self.slots.len() - 1 > tail_bits >> 6 {
            return Err("garbage in the padding word".into());
        }
        if self.meta[2 * self.nblocks] != 0 || self.meta[2 * self.nblocks + 1] != 0 {
            return Err("garbage in the padding block".into());
        }
        for (b, &expected) in expected_offsets.iter().enumerate() {
            if self.offset(b) != expected {
                return Err(format!(
                    "block {b}: offset {} != {expected}",
                    self.offset(b)
                ));
            }
        }
        for (b, v) in &self.big_offsets {
            if self.offsets[*b] != BIG_OFFSET || *v < BIG_OFFSET as usize {
                return Err(format!("block {b}: stale big offset"));
            }
        }
        if used != self.used {
            return Err(format!(
                "used slots: counted {used}, recorded {}",
                self.used
            ));
        }
        if len != self.len {
            return Err(format!("keys: counted {len}, recorded {}", self.len));
        }
        let noccupied: usize = (0..self.nblocks)
            .map(|b| self.meta[2 * b].count_ones() as usize)
            .sum();
        if noccupied != nruns {
            return Err(format!("occupied bits {noccupied} != runs {nruns}"));
        }
        Ok(())
    }
}

/// Raw table contents, see [`MementoFilter::dump`].
#[doc(hidden)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dump {
    pub quotient_bits: u32,
    pub occupieds: Vec<usize>,
    pub runends: Vec<usize>,
    pub slots: Vec<u64>,
}

struct Runs<'a> {
    filter: &'a MementoFilter,
    next_q: usize,
    cursor: usize,
}

impl Iterator for Runs<'_> {
    type Item = (usize, usize, usize);

    fn next(&mut self) -> Option<Self::Item> {
        let f = self.filter;
        let q = next_set_bit::<2, 0>(&f.meta, self.next_q, f.nslots)?;
        let start = q.max(self.cursor);
        let end = next_set_bit::<2, 1>(&f.meta, start, f.xnslots)? + 1;
        self.next_q = q + 1;
        self.cursor = end;
        Some((q, start, end))
    }
}
