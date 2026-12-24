//! Parameters of a filter.

use super::{Config, MementoFilter, DEFAULT_SEED, MIN_QBITS};
use crate::error::Error;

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
    /// Number of keys the filter should hold before it needs to expand
    /// (default: `1024`). The table gets the smallest power-of-two number of
    /// slots that holds them below [`max_load_factor`](Self::max_load_factor),
    /// assuming one slot per key.
    ///
    /// Keys that share a partition usually need less than that, but not
    /// always: a key inserted twice takes three slots, and three keys in one
    /// partition take four if `memento_bits` exceeds `fingerprint_bits + 1`.
    /// If such keys are common, the filter expands earlier, or with
    /// [`auto_expand(false)`](Self::auto_expand) reports [`Error::Full`]
    /// before it holds `keys` keys. A partition never needs more than 1.5
    /// slots per key, so asking for 1.5 times the number of keys allows for
    /// the worst case.
    pub fn capacity(mut self, keys: usize) -> Self {
        self.capacity = keys;
        self
    }

    /// Sets the table size directly to `2^bits` canonical slots, overriding
    /// [`capacity`](Self::capacity). At least 6.
    pub fn quotient_bits(mut self, bits: u32) -> Self {
        self.quotient_bits = Some(bits);
        self
    }

    /// Fingerprint length of freshly inserted entries, in bits (default:
    /// `10`). A query probes one or two partitions, and each probe is a false
    /// positive with probability at most about `load / 2^fingerprint_bits` in
    /// a table that has not expanded.
    ///
    /// Entries lose one fingerprint bit per expansion they live through, so
    /// this is also the number of doublings the oldest entry can survive. The
    /// shorter fingerprints match more often: once a table has doubled `k`
    /// times and filled up again, its false positive rate is about
    /// `1 + k / 2` times the one above.
    ///
    /// Quotient and fingerprint share the 64 bits of the hash, so a table has
    /// at most `2^(64 - fingerprint_bits)` slots, however it got there.
    pub fn fingerprint_bits(mut self, bits: u32) -> Self {
        self.fingerprint_bits = bits;
        self
    }

    /// Number of low key bits stored verbatim, the memento (default: `8`).
    /// Keys sharing the remaining high bits form one partition; a range query
    /// of length up to `2^memento_bits` touches at most two partitions.
    ///
    /// Choose it so that `2^memento_bits` is at least the length of the
    /// ranges you usually query. `fingerprint_bits + memento_bits` may be at
    /// most 63.
    pub fn memento_bits(mut self, bits: u32) -> Self {
        self.memento_bits = bits;
        self
    }

    /// Seed of the prefix hash. Two filters answer identically only if they
    /// were built with the same seed.
    pub fn seed(mut self, seed: u64) -> Self {
        self.seed = seed;
        self
    }

    /// Whether [`MementoFilter::insert`] doubles the table when the load
    /// factor is reached (default: `true`). When `false`, the table keeps its
    /// size and `insert` reports [`Error::Full`] once it has no room. Inserts
    /// become much slower before that, from a load of about `0.95` on.
    pub fn auto_expand(mut self, yes: bool) -> Self {
        self.auto_expand = yes;
        self
    }

    /// Fraction of canonical slots in use that triggers automatic expansion
    /// (default: `0.95`). Must be in `(0, 1]`.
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
    ///
    /// # Errors
    ///
    /// [`Error::InvalidParameters`] if a parameter is out of range or the
    /// table would not fit in memory. The limits are:
    ///
    /// * `memento_bits >= 1` and `fingerprint_bits >= 1`;
    /// * `memento_bits + fingerprint_bits <= 63` (a slot is one bit wider and
    ///   has to fit in 64 bits);
    /// * `6 <= quotient_bits` and `quotient_bits + fingerprint_bits <= 64`
    ///   (the hash has 64 bits), also if `quotient_bits` follows from
    ///   `capacity`;
    /// * `0 < max_load_factor <= 1`.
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
