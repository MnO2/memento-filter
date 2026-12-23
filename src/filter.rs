//! The Memento filter: its table layout, the [`MementoFilter`] type, and raw
//! access to slots and metadata. The operations live in the submodules:
//!
//! | module | contents | Lean counterpart |
//! | --- | --- | --- |
//! | `layout` | finding runs and free slots with rank/select | `Memento/Layout.lean` |
//! | `boxes` | parsing and encoding keepsake boxes | `Memento/Box.lean` |
//! | `query` | point and range queries | `physProbe`, `query` in `Memento/Filter.lean` |
//! | `insert`, `remove`, `expand` | updates, done in place | `State.insert`, `State.remove`, `State.expand` in `Memento/Abstract.lean` |
//! | `inspect` | table dumps and invariant checks for the tests | `table` in `Memento/Filter.lean` |
//! | `builder` | parameters | |
//!
//! `docs/design.md` in the repository explains the design with pictures; what
//! follows is the reference for the code.
//!
//! # Keys, quotients and fingerprints
//!
//! A key is split into a `prefix` (high bits) and a `memento` (low `r` bits).
//! The prefix is hashed; the low `Q` hash bits are the *quotient* (the
//! canonical slot of the key), the next `f` bits the *fingerprint*.
//!
//! # Slots
//!
//! Every slot is `W = f + 1 + r` bits: an `(f + 1)`-bit fingerprint *field*
//! above an `r`-bit memento. A field stores a variable-length fingerprint
//! InfiniFilter-style: `field = (bits << 1 | 1) << age`, where `age` counts the
//! expansions the entry has survived and `bits` are its `f - age` remaining
//! fingerprint bits. A field is therefore never zero, and a zero field marks a
//! slot that continues the keepsake box before it.
//!
//! # Keepsake boxes
//!
//! Entries with the same quotient and field share one *keepsake box*. A box
//! with field `phi` and sorted mementos `m_1 <= ... <= m_k` is:
//!
//! * `k = 1`: `[phi | m_1]`
//! * `k = 2`, `m_1 < m_2`: `[phi | m_1] [0 | m_2]`
//! * otherwise: `[phi | m_k] [0 | m_1]` followed by a *tail*: a stream of
//!   `r`-bit cells packed across the following slots, holding the count
//!   `k - 2` and then `m_2 .. m_{k-1}` in order. The count is written as
//!   digits in base `B = 2^r - 1`: a cell equal to `B` means "add `B` and
//!   continue", any smaller cell is the final digit.
//!
//! The first two cases are told apart from the third by the order of the two
//! mementos: ascending means "pair", anything else "maximum, minimum, tail".
//!
//! # Runs and metadata
//!
//! The boxes of one quotient form a *run*, ordered by `phi`. Runs are stored
//! in quotient order; each starts at its quotient or, if that slot is taken,
//! right after the previous run. The table does not wrap around: it has spare
//! slots past the `2^Q` canonical ones for the runs pushed off the end.
//!
//! As in a Rank-and-Select Quotient Filter, two bitmaps describe where the
//! runs are: `occupied[q]` says that quotient `q` has a run, `runend[i]` that
//! slot `i` is the last slot of some run. The run of `q` ends at the
//! `rank(occupied, q)`-th set bit of `runend`. To keep that local, the table
//! is cut into blocks of 64 slots, and each block records its *offset*: how
//! many of its leading slots belong to runs of earlier blocks.
//!
//! # Canonical form
//!
//! Unused slots and unused tail bits are zero, so the whole table is a
//! function of the multiset of `(quotient, field, memento)` entries it
//! stores, whatever the order of the operations that produced it. The Lean
//! model in `lean/` defines that function and proves that lookups decode it;
//! the tests compare this implementation with it bit for bit.

mod boxes;
mod builder;
mod expand;
mod insert;
mod inspect;
mod layout;
mod query;
mod remove;

pub use builder::Builder;
pub use inspect::Dump;

use crate::bits::{get_bits, mask, set_bits};
use crate::error::Error;
use crate::hash::mix64;
use std::collections::HashMap;
use std::fmt;

/// Marker in the compact offset array: the real value lives in `big_offsets`.
const BIG_OFFSET: u16 = u16::MAX;
/// Smallest table: one block of 64 canonical slots.
const MIN_QBITS: u32 = 6;
/// Slot arrays at least this large (in bytes) are assumed not to be cache
/// resident; see `MementoFilter::eager`.
const EAGER_THRESHOLD_BYTES: usize = 4 << 20;
/// Default hash seed.
const DEFAULT_SEED: u64 = 0x9E37_79B9_7F4A_7C15;

/// `vec![0; n]`, or `None` if the memory cannot be allocated; `vec!` itself
/// would abort the process.
///
/// Stable Rust has no fallible allocation of zeroed memory, so the size is
/// tried first and given back. (Filling a reserved vector by hand would work
/// too, but touches every page of a table that may stay mostly empty.) If
/// another thread takes the memory in between, this still aborts.
fn zeroed<T: Clone + Default>(n: usize) -> Option<Vec<T>> {
    let mut trial: Vec<T> = Vec::new();
    trial.try_reserve_exact(n).ok()?;
    // An allocation that is never used may be optimized away, and the check
    // with it.
    std::hint::black_box(&mut trial);
    drop(trial);
    Some(vec![T::default(); n])
}

/// The parameters that survive an expansion.
#[derive(Debug, Clone, Copy)]
struct Config {
    /// Memento bits.
    r: u32,
    /// Fingerprint bits of a fresh entry.
    f: u32,
    seed: u64,
    auto_expand: bool,
    max_load: f64,
    max_range_probes: u64,
}

/// The three shapes of a keepsake box; see the [module documentation](self).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// One memento, one slot.
    Single,
    /// Two distinct mementos, two slots.
    Pair,
    /// Maximum, minimum, and a tail holding a count and the mementos between.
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
///
/// ```
/// use memento_filter::MementoFilter;
///
/// let mut filter = MementoFilter::new(1000, 12, 8)?;
/// filter.insert(500)?;
/// assert!(filter.may_contain_range(400, 600));
/// assert!(!filter.may_contain_range(501, 600));
/// assert!(filter.remove(500));
/// assert!(filter.is_empty());
/// # Ok::<(), memento_filter::Error>(())
/// ```
///
/// Queries take `&self` and updates `&mut self`; the filter is `Send` and
/// `Sync`, so it can be shared between threads behind a lock of your choice.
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
    /// Low `r` bits: the memento of a slot or key.
    mmask: u64,
    /// Low `f` bits.
    fpmask: u64,
    /// Low `f + 1` bits: a fingerprint field.
    fieldmask: u64,
    /// Canonical slots: `2^qbits`.
    nslots: usize,
    /// Physical slots, a multiple of 64: the canonical ones and the spare
    /// ones behind them.
    xnslots: usize,
    /// Blocks of 64 physical slots.
    nblocks: usize,
    /// Two words per block, interleaved so that they share a cache line:
    /// occupied bits at `2 * block`, run-end bits at `2 * block + 1`. One
    /// padding block at the end.
    meta: Vec<u64>,
    /// Per block: number of leading slots used by runs of earlier blocks.
    /// [`BIG_OFFSET`] means "look in `big_offsets`".
    offsets: Vec<u16>,
    /// Offsets that do not fit in 16 bits, by block. Only a box of tens of
    /// thousands of slots produces one.
    big_offsets: HashMap<usize, usize>,
    /// Bit-packed slots, `w` bits each, plus one padding word.
    slots: Vec<u64>,
    /// Slots in use.
    used: usize,
    /// Keys stored (counting duplicates).
    len: usize,
    auto_expand: bool,
    /// Boxes without a fingerprint bit left. The table can only double while
    /// there are none.
    exhausted: usize,
    /// For tables too large for the cache: touch the canonical slot of a
    /// quotient before its metadata is examined, so that the cache misses on
    /// the two arrays overlap instead of following one another.
    eager: bool,
    max_load: f64,
    /// Number of used slots at which `insert` expands the table.
    expand_at: usize,
    max_range_probes: u64,
    /// Reusable buffers, so that updates do not allocate.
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
    /// and memento sizes; other parameters take their defaults. Shorthand for
    /// [`builder`](Self::builder) with those three settings.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidParameters`] under the same conditions as
    /// [`Builder::build`].
    pub fn new(capacity: usize, fingerprint_bits: u32, memento_bits: u32) -> Result<Self, Error> {
        Builder::default()
            .capacity(capacity)
            .fingerprint_bits(fingerprint_bits)
            .memento_bits(memento_bits)
            .build()
    }

    /// Validates the parameters and allocates an empty table of `2^qbits`
    /// canonical slots.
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
        // The largest array first: if anything does not fit, it is this one.
        let slots = zeroed(slot_words).ok_or(too_big)?;
        let meta = zeroed(2 * (nblocks + 1)).ok_or(too_big)?;
        let offsets = zeroed(nblocks + 1).ok_or(too_big)?;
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
            meta,
            offsets,
            big_offsets: HashMap::new(),
            slots,
            used: 0,
            len: 0,
            auto_expand: cfg.auto_expand,
            exhausted: 0,
            eager: slot_words * 8 >= EAGER_THRESHOLD_BYTES,
            max_load: cfg.max_load,
            expand_at: ((nslots as f64) * cfg.max_load) as usize,
            max_range_probes: cfg.max_range_probes,
            scratch_ms: Vec::new(),
            scratch_slots: Vec::new(),
            scratch_empties: Vec::new(),
        })
    }

    /// The parameters a table of another size inherits.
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

    /// Number of canonical slots (`2^quotient_bits`). This is not a number of
    /// keys: a key takes one slot if it is alone in its partition and usually
    /// less if it is not; [`Builder::capacity`] has the exceptions.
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

    /// Heap memory used by the filter's tables, in bytes: `fingerprint_bits +
    /// memento_bits + 1` bits per slot for the slots and 2.25 bits per slot of
    /// metadata.
    pub fn memory_usage(&self) -> usize {
        self.meta.len() * 8 + self.offsets.len() * 2 + self.slots.len() * 8
    }

    // ------------------------------------------------------------------
    // Raw access to slots, metadata bits and block offsets
    // ------------------------------------------------------------------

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

    /// Number of leading slots of block `b` that belong to runs of earlier
    /// blocks.
    #[inline(always)]
    fn offset(&self, b: usize) -> usize {
        let o = self.offsets[b];
        if o != BIG_OFFSET {
            o as usize
        } else {
            self.big_offset(b)
        }
    }

    /// Offset of a block whose offset does not fit in 16 bits.
    #[cold]
    fn big_offset(&self, b: usize) -> usize {
        self.big_offsets[&b]
    }

    /// Sets the offset of block `b`, moving it into or out of `big_offsets`
    /// as needed.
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
}
