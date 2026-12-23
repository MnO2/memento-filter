//! The error type.

use std::fmt;

/// Errors reported by [`MementoFilter`](crate::MementoFilter).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// The requested parameters are out of range; the message says which.
    InvalidParameters(&'static str),
    /// There is no room for the entry and the filter could not (or was told
    /// not to) expand. The filter is unchanged.
    Full,
    /// Expansion would need a fingerprint bit from an entry that has none
    /// left. Entries lose one bit per expansion they survive, so a filter can
    /// grow by at most `2^fingerprint_bits` relative to its oldest entry.
    FingerprintExhausted,
    /// Expansion would need more than the 64 hash bits available, or a table
    /// too large to address or to allocate.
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
            Error::QuotientLimit => {
                f.write_str("cannot expand: hash bits exhausted or table too large")
            }
        }
    }
}

impl std::error::Error for Error {}
