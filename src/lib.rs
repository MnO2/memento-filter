//! A Memento filter: a dynamic, expandable range filter.
//!
//! A range filter answers "may the set contain a key in `[lo, hi]`?" without
//! false negatives, so that an empty range can be skipped before touching an
//! index or the disk. The Memento filter (Eslami & Dayan, SIGMOD 2025) is the
//! first range filter that supports inserts, deletes and growth while keeping
//! a false positive rate that does not depend on the workload.
//!
//! ```
//! use memento_filter::MementoFilter;
//!
//! // ~1000 keys, 12-bit fingerprints, 8-bit mementos (ranges up to 256 long
//! // touch at most two partitions).
//! let mut filter = MementoFilter::new(1000, 12, 8)?;
//! filter.insert(0x3A)?;
//! filter.insert(0x3C)?;
//!
//! assert!(filter.may_contain(0x3A));
//! assert!(filter.may_contain_range(0x3B, 0x3D)); // 0x3C is in range
//! assert!(!filter.may_contain_range(0x35, 0x39)); // same partition, no key
//!
//! assert!(filter.remove(0x3C));
//! assert!(!filter.may_contain_range(0x3B, 0x3D));
//! # Ok::<(), memento_filter::Error>(())
//! ```
//!
//! # How it works
//!
//! Each key is split into a *prefix* (high bits) and a *memento* (low
//! `memento_bits` bits). Keys with the same prefix form a partition. The
//! prefix is hashed to a slot and a fingerprint in a quotient filter, and the
//! partition's mementos are stored right next to the fingerprint. A range
//! query hashes the (at most two, for short ranges) prefixes it touches and
//! compares the stored mementos with the range.
//!
//! A false positive requires a queried prefix to collide with the hash of a
//! stored one, whatever the keys and queries look like.
//!
//! # Choosing the parameters
//!
//! * [`memento_bits`](Builder::memento_bits): pick it so that
//!   `2^memento_bits` is at least the length of the ranges you usually query.
//!   Such a range costs at most two probes.
//! * [`fingerprint_bits`](Builder::fingerprint_bits): each probe is a false
//!   positive with probability at most about `load / 2^fingerprint_bits`.
//!   Growth raises this: a table that has doubled `k` times and is full again
//!   is at about `1 + k / 2` times that.
//! * [`capacity`](Builder::capacity): the number of keys expected. The filter
//!   grows on its own beyond that unless told not to.
//!
//! A slot takes `fingerprint_bits + memento_bits + 1` bits plus 2.25 bits of
//! metadata. A key that is alone in its partition costs one slot, and one that
//! shares it with many others as little as `memento_bits` bits.
//! [`Builder::capacity`] has the few cases where a key costs more than a slot.
//!
//! # Behaviour worth knowing
//!
//! * **Duplicates are counted.** A key inserted twice has to be removed twice.
//! * **Remove only what was inserted.** As in every fingerprint-based filter,
//!   removing a key that is not present may remove a colliding entry instead
//!   and cause false negatives for the key that entry stood for.
//! * **Very long ranges are answered conservatively.** A query that spans more
//!   than [`max_range_probes`](Builder::max_range_probes) partitions answers
//!   `true` for any non-empty filter instead of probing them all.
//! * **Growth is bounded.** Every doubling takes one fingerprint bit from the
//!   entries already stored; [`MementoFilter::expand`] fails once the oldest
//!   entry has none left, i.e. after the table has grown by a factor of
//!   `2^fingerprint_bits` since that entry was inserted. Quotient and
//!   fingerprint also have to fit in 64 hash bits, so no table grows beyond
//!   `2^(64 - fingerprint_bits)` slots; that matters for long fingerprints
//!   only.
//! * **A table that cannot grow gets slow before it is full.** Inserts keep
//!   working until it is physically full, but each one shifts everything up to
//!   the next free slot. Beyond a load of about 0.95 that distance climbs
//!   steeply: the last inserts take hundreds of times as long as those at 0.9,
//!   and more in a large table.
//! * **Keys are `u64`.** Longer or variable-length keys have to be mapped to
//!   64 bits in an order-preserving way first.
//!
//! # Guarantees and verification
//!
//! The directory `lean/` of the repository contains a Lean 4 model of this
//! data structure with machine-checked proofs that queries have no false
//! negatives, that false positives are exactly hash collisions, and that the
//! slot encoding used here is decoded correctly by the lookup procedure. The
//! Rust code is tied to that model by differential tests that compare the two
//! bit for bit; `docs/verification.md` says what is and is not covered.
//!
//! The crate has no dependencies and no `unsafe` code, with one exception: on
//! x86-64 targets compiled with the `bmi2` target feature, `select` uses the
//! `pdep` instruction through its intrinsic.

#![deny(unsafe_code)]
#![warn(missing_docs)]

mod bits;
mod error;
mod filter;
mod hash;

pub use error::Error;
pub use filter::{Builder, MementoFilter};

#[doc(hidden)]
pub use filter::Dump;

/// Compiles and runs the Rust examples of the READMEs as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
#[doc = include_str!("../README.zh-TW.md")]
struct ReadmeExamples;

#[doc(hidden)]
pub mod internals {
    //! Exposed for the test-suite's independent reference model only; not
    //! part of the API.
    pub use crate::hash::mix64;
}
