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
//! let mut filter = MementoFilter::new(1000, 12, 8).unwrap();
//! filter.insert(0x3A).unwrap();
//! filter.insert(0x3C).unwrap();
//!
//! assert!(filter.may_contain(0x3A));
//! assert!(filter.may_contain_range(0x3B, 0x3D)); // 0x3C is in range
//! assert!(!filter.may_contain_range(0x35, 0x39)); // same partition, no key
//!
//! assert!(filter.remove(0x3C));
//! assert!(!filter.may_contain_range(0x3B, 0x3D));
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
//! # Guarantees and verification
//!
//! The directory `lean/` contains a Lean 4 model of this data structure with
//! machine-checked proofs that queries have no false negatives, that false
//! positives are exactly hash collisions, and that the slot encoding used
//! here is decoded correctly by the lookup procedure. The Rust code is tied
//! to that model by differential tests that compare the two bit for bit; see
//! the README for what is and is not covered.

#![deny(unsafe_code)]
#![warn(missing_docs)]

mod bits;
mod filter;

pub use filter::{Builder, Error, MementoFilter};

#[doc(hidden)]
pub use filter::Dump;

#[doc(hidden)]
pub mod internals {
    //! Exposed for the test-suite's independent reference model only.
    pub use crate::filter::mix64;
}
