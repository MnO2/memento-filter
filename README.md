# memento-filter

[![crates.io](https://img.shields.io/crates/v/memento-filter.svg)](https://crates.io/crates/memento-filter)
[![docs.rs](https://docs.rs/memento-filter/badge.svg)](https://docs.rs/memento-filter)
[![CI](https://github.com/MnO2/memento-filter/actions/workflows/ci.yml/badge.svg)](https://github.com/MnO2/memento-filter/actions/workflows/ci.yml)
![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)
![MSRV 1.82](https://img.shields.io/badge/rustc-1.82%2B-orange)

**English** | [繁體中文](README.zh-TW.md)

A Rust implementation of the **Memento filter** (Eslami and Dayan, SIGMOD
2025): a *range filter* that supports inserts, deletes and growth, together
with a Lean 4 model of the data structure whose correctness is machine-checked.

An ordinary filter answers "is this key present?". A range filter answers "is
there any key in `[lo, hi]`?", which is what a storage engine needs to skip a
sorted run or a disk read for a range scan that would come back empty.

- **Dynamic.** Insert, remove, point query, range query, and expansion by
  doubling, all on the same structure.
- **Robust.** No false negatives. A false positive requires a hash collision
  between key *prefixes*, so the false positive rate does not depend on how
  keys or queries are distributed.
- **Fast.** With one key per partition and a table that fits in cache,
  queries take 10 to 40 ns and inserts under 50 ns. Next to the authors' C
  implementation at equal memory, inserts, negative queries and removes are
  1.1 to 4 times as fast and positive queries level or faster, while the
  authors' implementation has half the false positive rate
  ([benchmarks](#performance)).
- **Checked.** A Lean 4 model with proofs of the properties above; the Rust
  code is tested to match that model bit for bit ([verification](#verification)).
- **Small.** No dependencies, and no `unsafe` code apart from one `pdep`
  intrinsic call on x86-64 with BMI2.

```rust
use memento_filter::{Error, MementoFilter};

fn main() -> Result<(), Error> {
    // About 1000 keys, 12-bit fingerprints, 8-bit mementos: a range of up to
    // 256 keys touches at most two partitions.
    let mut filter = MementoFilter::new(1000, 12, 8)?;
    filter.insert(0x3A)?;
    filter.insert(0x3C)?;

    assert!(filter.may_contain(0x3A));
    assert!(filter.may_contain_range(0x3B, 0x3D)); // 0x3C is in the range
    assert!(!filter.may_contain_range(0x35, 0x39)); // same partition, but no key

    assert!(filter.remove(0x3C));
    assert!(!filter.may_contain_range(0x3B, 0x3D));
    Ok(())
}
```

## Contents

- [Using it](#using-it)
- [Choosing the parameters](#choosing-the-parameters)
- [Behaviour worth knowing](#behaviour-worth-knowing)
- [How it works](#how-it-works)
- [Performance](#performance)
- [Verification](#verification)
- [Repository layout](#repository-layout)
- [Development](#development)
- [Limitations](#limitations)
- [References](#references)
- [License](#license)

## Using it

```bash
cargo add memento-filter
```

or, in `Cargo.toml`:

```toml
[dependencies]
memento-filter = "0.1"
```

It needs Rust 1.82 or newer and nothing else.

The API is one type, [`MementoFilter`](src/filter.rs), and its
[`Builder`](src/filter/builder.rs):

| method | |
| --- | --- |
| `MementoFilter::new(capacity, fingerprint_bits, memento_bits)` | a filter with default settings |
| `MementoFilter::builder()` | all settings: table size, seed, automatic expansion, load factor, probe cap |
| `insert(key)` | adds a key; duplicates are counted |
| `remove(key)` | removes one occurrence of a key that is present |
| `may_contain(key)` | point query |
| `may_contain_range(lo, hi)` | inclusive range query |
| `may_contain_in(range)` | the same for any Rust range, e.g. `10..20` or `..=99` |
| `expand()` | doubles the table; `insert` does this on its own by default |
| `len()`, `capacity()`, `load_factor()`, `memory_usage()`, … | statistics |

The full API documentation is on [docs.rs](https://docs.rs/memento-filter).
Three runnable examples in the repository show the API in use:

```bash
cargo run --example basic                  # a tour of the API
cargo run --release --example range_scan   # skipping sorted runs in a range scan
cargo run --release --example growth       # automatic expansion and its limit
```

`range_scan` simulates what the filter is for: 200 000 short scans over eight
sorted runs, with one filter per run.

```text
200000 scans over 8 runs of 200000 keys
  without filters: 1600000 run reads
  with filters:    50494 run reads (50356 needed, 138 wasted), 96.8% of the reads avoided
  false positives: 0.0089% of the empty lookups
  filter memory:   31.1 bits per key
```

## Choosing the parameters

| parameter | meaning | how to choose |
| --- | --- | --- |
| `memento_bits` (`r`) | The low `r` bits of a key are stored as they are; the remaining high bits, the *prefix*, are hashed. | So that `2^r` is at least the length of the ranges you usually query. Such a range costs at most two probes. |
| `fingerprint_bits` (`f`) | Fingerprint length of a new entry. | Each probe is a false positive with probability at most about `load / 2^f`. Growth raises this: a table that has doubled `k` times and is full again is at about `1 + k/2` times that. |
| `capacity` | Expected number of keys. | The table doubles on its own beyond that, unless `auto_expand(false)`. It is sized for one slot per key; duplicates and small partitions [can need up to 1.5](docs/design.md#space). |

A slot takes `f + r + 1` bits, plus 2.25 bits of metadata. With one key per
partition that is `(f + r + 3.25) / 0.9` bits per key at 90% load, about 20
bits for `f = 10, r = 5`. Keys that share a partition share its fingerprint,
and for well-filled partitions the cost approaches `r` bits per key.
[docs/design.md](docs/design.md#space) has the arithmetic.

## Behaviour worth knowing

- **Duplicates are counted.** A key inserted twice has to be removed twice.
- **Remove only keys that are present.** As with every fingerprint-based
  filter, removing a key that was never inserted can remove a colliding entry
  instead and cause false negatives for the key it stood for.
- **Very long ranges are answered conservatively.** A query spanning more than
  `max_range_probes` partitions (256 by default) is not probed partition by
  partition: the filter answers `true` unless it is empty.
- **Growth is bounded.** Each doubling takes one fingerprint bit from the
  entries already stored, and new entries get full-length fingerprints. Once
  the oldest entry has no bit left, `expand()` returns
  `Error::FingerprintExhausted`: a filter grows by at most a factor of `2^f`
  relative to its oldest entry. Quotient and fingerprint also have to fit in 64
  hash bits, so no table grows beyond `2^(64 - f)` slots; that matters for long
  fingerprints only.
- **A table that cannot grow gets slow before it is full.** Inserts keep working
  until it is physically full, but each one shifts everything up to the next
  free slot. Beyond a load of about 0.95 that distance climbs steeply: the last
  inserts take hundreds of times as long as those at 0.9, and more in a large
  table.
- **Keys are `u64`.** Longer or variable-length keys have to be mapped to 64
  bits in an order-preserving way first.
- **Thread safety.** Queries take `&self` and updates `&mut self`. The filter
  is `Send + Sync` and does no locking of its own.

## How it works

Each key is split into a *prefix* (high bits) and a *memento* (low `r` bits).
Keys with the same prefix form a partition. The prefix is hashed to a position
and a fingerprint in a rank-and-select quotient filter, and all mementos of
the partition are stored together at that position, next to the fingerprint,
in what the paper calls a *keepsake box*.

```text
key 0x3A = 0011 1010      prefix 0011 -> hash -> slot, fingerprint
                          memento 1010 -> stored next to the fingerprint
```

A range query hashes the prefixes it touches, at most two when the range is
no longer than a partition, and compares the stored mementos with the range.
Since only prefixes are hashed, order within a partition is preserved, and
the only source of error is two prefixes with colliding hashes.

[docs/design.md](docs/design.md) describes the table layout, the slot encoding
with variable-length fingerprints, each operation, and the implementation
techniques that matter for speed.

## Performance

Nanoseconds per operation, written as `this crate / the authors' C
implementation`: Apple M4 Pro, one thread, tables 90% full, the same keys and
queries for both, the same amount of memory for both. `sparse` has one key per
partition, `dense` about 26.

| slots | workload | insert | point hit | point miss | range hit | range miss | remove |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 2¹⁶ | sparse | 44 / 49 | 22 / 26 | 10 / 20 | 31 / 33 | 11 / 18 | 93 / 166 |
| 2¹⁶ | dense | 119 / 137 | 48 / 47 | 2.3 / 4.9 | 42 / 38 | 2.9 / 5.7 | 222 / 531 |
| 2²⁰ | sparse | 49 / 56 | 31 / 33 | 18 / 29 | 41 / 42 | 18 / 29 | 96 / 197 |
| 2²⁰ | dense | 136 / 154 | 56 / 63 | 4.0 / 6.9 | 51 / 51 | 4.3 / 8.1 | 248 / 612 |
| 2²⁴ | sparse | 90 / 111 | 60 / 64 | 30 / 54 | 69 / 86 | 34 / 56 | 197 / 517 |
| 2²⁴ | dense | 208 / 254 | 106 / 180 | 7.9 / 20 | 90 / 132 | 8.4 / 24 | 462 / 1767 |
| 2²⁶ | sparse | 108 / 125 | 77 / 72 | 48 / 60 | 92 / 97 | 47 / 62 | 247 / 621 |
| 2²⁶ | dense | 232 / 276 | 135 / 207 | 9.7 / 25 | 118 / 150 | 11 / 30 | 557 / 2218 |

- **Inserts** are 1.1 to 1.25 times as fast in this crate, **negative
  queries** 1.1 to 2.8 times, and **removes** 1.8 to 4 times.
- **Positive queries** are a tie in cache and with one key per partition
  (from 9% slower to 25% faster); for large tables with many keys per
  partition this crate is 1.3 to 1.7 times as fast.
- **The authors' implementation has half the false positive rate at the same
  memory.** This crate spends one bit per slot on a marker for variable-length
  fingerprints, which the reference spends on the fingerprint itself. At equal
  fingerprint length the rates are equal and this crate's tables are 5 to 7%
  larger.
- Tables of 2²⁴ slots and more do not fit in cache, and their times are
  mostly memory latency.

These numbers come from one ARM machine that was not idle, and the reference,
which is written for x86-64, was patched to compile there.
[docs/benchmarks.md](docs/benchmarks.md) has the method, the results for both
pairings (equal memory and equal fingerprint length), the caveats, and the
commands to reproduce them.

## Verification

The directory [`lean/`](lean) is a Lean 4 development (no Mathlib, no `sorry`,
standard axioms only) that models the filter down to the bits in its slots
and proves, for an arbitrary hash function:

- **No false negatives.** After any sequence of inserts, removals of present
  keys and expansions, a range that contains a stored key is reported.
- **False positives are hash collisions.** If a range is reported, some key in
  it has the same memento as a stored key and a prefix hash that agrees with
  that key's on at least the quotient bits.
- **The encoding round-trips.** Keepsake boxes are parsed back exactly as they
  were written, and rank/select over the two metadata bitmaps finds the run
  that was laid out.

The proofs are about the Lean model, not about the Rust source. The two are
connected by tests, the approach used for AWS Cedar:

1. The model is compiled to an executable. Scripts of operations are run
   through it and replayed on the Rust filter; answers and every slot of the
   table must be identical. Sixteen such scripts are checked in and run by
   `cargo test`; CI also generates fresh ones.
2. An independent, deliberately naive model written in Rust is compared with
   the filter after every operation of long random workloads.
3. A mutation test injects 52 bugs into the filter, one at a time; the tests
   catch all of them.

[docs/verification.md](docs/verification.md) lists the theorems, the
assumptions, and what is not covered. The main gaps: the Rust code itself is
not proved, and the false positive *probability* is tested statistically, not
formalized.

## Repository layout

```text
src/
  lib.rs              crate documentation and exports
  filter.rs           the MementoFilter type and the table layout
  filter/             layout (rank/select), boxes (encoding), query, insert,
                      remove, expand, builder, inspect
  bits.rs             bit-field access, bit-range moves, select
  hash.rs, error.rs
examples/             basic, range_scan, growth
benches/
  throughput.rs       the benchmark
  reference/          driver for the authors' C implementation
tests/
  api.rs              behaviour of the public API
  alloc.rs            behaviour when memory runs out
  model.rs            randomized comparison with the reference model
  lean_conformance.rs comparison with the Lean model
  common/             the reference model, written in Rust
  lean_vectors/       scripts and the Lean model's output for them
lean/                 the Lean 4 model and proofs
docs/                 design.md, verification.md, benchmarks.md
scripts/              check-lean.sh, mutation-test.py, bench-reference.sh,
                      bench-report.py
```

## Development

```bash
cargo test                                    # everything that needs no Lean
cargo clippy --all-targets -- -D warnings
cargo bench --bench throughput                # this crate's numbers
./scripts/check-lean.sh                       # build the proofs, audit axioms
python3 scripts/mutation-test.py              # a few minutes
./scripts/bench-reference.sh 20 24            # against the authors' code
```

`check-lean.sh` needs [elan](https://github.com/leanprover/elan).
`bench-reference.sh` downloads and compiles the authors' implementation; see
the top of the script. [CONTRIBUTING.md](CONTRIBUTING.md) has the details.

## Limitations

- No secondary filter chain: growth stops when the oldest entries run out of
  fingerprint bits (see [above](#behaviour-worth-knowing)).
- No serialization, bulk loading, merging, or iteration over stored keys.
- Keys are fixed-length 64-bit integers.
- The slot encoding is this crate's own, so tables are not interchangeable
  with the authors' implementation.

## References

- Navid Eslami and Niv Dayan. *Memento Filter: A Fast, Dynamic, and Robust
  Range Filter.* SIGMOD 2025. [arXiv:2408.05625](https://arxiv.org/abs/2408.05625).
  The authors' implementation: <https://github.com/n3slami/Memento_Filter>.
- Prashant Pandey, Michael A. Bender, Rob Johnson and Rob Patro. *A
  General-Purpose Counting Filter: Making Every Bit Count.* SIGMOD 2017.
- Niv Dayan, Ioana Bercea, Pedro Reviriego and Rasmus Pagh. *InfiniFilter:
  Expanding Filters to Infinity and Beyond.* SIGMOD 2023.

This crate is an independent implementation of the paper's idea. It contains
no code from the authors' implementation, which is licensed under GPL-3.0 and
is only downloaded, at the user's request, by the comparison benchmark.

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or
[MIT license](LICENSE-MIT) at your option.

Unless you explicitly state otherwise, any contribution intentionally
submitted for inclusion in this work by you, as defined in the Apache-2.0
license, shall be dual licensed as above, without any additional terms or
conditions.
