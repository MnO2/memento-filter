# Changelog

All notable changes to this project are recorded here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and the project
follows [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## Unreleased

### Fixed

- A table that cannot be allocated no longer aborts the process.
  `Builder::build` returns `Error::InvalidParameters`, as documented, and
  `expand` returns `Error::QuotientLimit`. `insert` keeps using the table it has
  until that is full.
- Documentation: the false positive rate of a filter that has expanded is
  higher than `load / 2^fingerprint_bits`, and a key can take up to 1.5 slots, so
  `Builder::capacity` is not a guarantee.
- Documentation: a table has at most `2^(64 - fingerprint_bits)` slots, and
  inserts into a table that cannot grow become slow before it is full.
- The error for a `capacity` that needs too many quotient bits says so. It only
  named `quotient_bits`, which the caller may not have set.

### Changed

- Adding or removing a copy of the largest key of a partition no longer shifts
  the partition's other keys. Storing many copies of one key is much faster.

## 0.1.1 - 2026-12-22

### Fixed

- `insert` no longer stops expanding the table for good after an expansion has
  failed once. It grows the table again as soon as the entries that had run out
  of fingerprint bits are removed; before, it returned `Error::Full` although
  `expand()` would have succeeded.

## 0.1.0 - 2026-11-28

First public version, published on crates.io.

### Added

- `MementoFilter`: a dynamic range filter over `u64` keys with point queries,
  inclusive range queries, inserts, deletes and expansion by doubling.
- `Builder` for the table size, fingerprint and memento widths, hash seed,
  automatic expansion and its load factor, and the cap on probes per query.
- A Lean 4 model of the data structure (`lean/`) with proofs that queries have
  no false negatives, that every positive answer is a hash collision, and that
  the slot encoding is decoded correctly.
- Tests that tie the implementation to that model: golden vectors produced by
  the Lean executable, a live differential test against it, and a randomized
  comparison with an independent reference model written in Rust.
- A mutation-testing script for the filter's update and query paths.
- A benchmark, a script that runs it side by side with the authors' C
  implementation, and the measured results (`docs/benchmarks.md`).

### Not included

- The secondary filter chain the paper uses to grow past the point where the
  oldest entries run out of fingerprint bits.
- Serialization, bulk loading, merging and iteration over stored keys.
