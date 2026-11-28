# Benchmarks

This crate measured next to the authors' C implementation of Memento filter
([n3slami/Memento_Filter](https://github.com/n3slami/Memento_Filter), commit
`ded520c`), on the same machine, with the same keys and the same queries.

- [Summary](#summary)
- [Setup](#setup)
- [What is measured](#what-is-measured)
- [Two ways to pair the implementations](#two-ways-to-pair-the-implementations)
- [Results at equal memory](#results-at-equal-memory)
- [Results at equal fingerprint length](#results-at-equal-fingerprint-length)
- [Reading the results](#reading-the-results)
- [Space and false positive rate](#space-and-false-positive-rate)
- [What the two implementations offer](#what-the-two-implementations-offer)
- [Caveats](#caveats)
- [Reproducing](#reproducing)

## Summary

With both tables 90% full and using the same amount of memory:

- **Inserts** are 1.1 to 1.25 times as fast in this crate, at every table size
  and for both workloads.
- **Negative queries**, the ones a filter exists for, are 1.1 to 2.8 times as
  fast.
- **Removes** are 1.8 to 4 times as fast.
- **Positive queries** are a tie while the table fits in cache or holds one
  key per partition: between 9% slower and 25% faster than the reference.
  For large tables with long keepsake boxes this crate is 1.3 to 1.7 times as
  fast.
- **False positives.** At equal memory the reference's false positive rate is
  half of this crate's, because this crate spends one bit per slot on a marker
  that the reference spends on the fingerprint. At equal fingerprint length
  the rates are equal and this crate's tables are 5 to 7% larger.

The measurements come from one ARM machine that was not idle, with the
reference patched to compile there. [Caveats](#caveats) has the details.

## Setup

| | |
| --- | --- |
| Machine | Apple M4 Pro (8 performance and 4 efficiency cores), 24 GB RAM, macOS 27.0 |
| Caches | 64 KiB L1d per core, 16 MiB L2 per cluster of four performance cores; 16 KiB pages |
| This crate | rustc 1.97.0, `--release` (`opt-level = 3`, thin LTO, one codegen unit), `-C target-cpu=native` |
| Reference | Apple clang 17.0.0, `-O3 -ffast-math -flto -DNDEBUG -mcpu=native`: the optimization level of its own build (`-Ofast`), plus LTO and the native CPU |
| Threads | one |

**The reference had to be patched to run on this machine.** It is written for
x86-64 and uses inline assembly for `popcnt` and bit scans.
[`benches/reference/portable.py`](../benches/reference/portable.py) replaces
five such helpers with the equivalent compiler builtins and changes nothing
else. ARM has no `pdep`, so the reference's `select` runs its own table-based
fallback; this crate also uses a table-based broadword `select` there. On
x86-64 with BMI2 both would use `pdep` instead. See [Caveats](#caveats).

Both programs follow one protocol, described at the top of
[`benches/throughput.rs`](../benches/throughput.rs) and mirrored in
[`benches/reference/driver.c`](../benches/reference/driver.c), which only
calls the reference's public API (`qf_insert_single`, `qf_point_query`,
`qf_range_query`, `qf_delete_single`, without locking).

## What is measured

A table of `2^q` slots is filled from empty until this crate's table is 90%
full, queried, and then churned. The reference is given exactly the same keys.

| workload | keys | parameters | what it stresses |
| --- | --- | --- | --- |
| `sparse` | uniformly random | `r = 5` | one key per partition: every keepsake box is a single slot |
| `dense` | random keys inside `2^(q-4)` scattered partitions of 1024 keys | `r = 10` | about 26 keys per partition at every table size: long keepsake boxes with tails |

| column | meaning |
| --- | --- |
| insert | average over the whole fill, from empty to 90% load |
| point hit | `may_contain(k)` for stored keys |
| point miss | `may_contain(k)` for keys from a region that holds none |
| range hit | a range half a partition long around a stored key |
| range miss, 1 partition | an empty range inside one partition: one probe |
| range miss, 2 partitions | an empty range half a partition long that may cross a boundary: up to two probes |
| remove | removing a quarter of the queried keys from the full table |
| reinsert | putting them back |

Queries are timed as the fastest of several passes over two million inputs (or
all keys, if fewer), after a warm-up pass. Inserts and removes are timed once
per run, since they change the table. Runs alternate between the two
implementations, and the tables show the median over the runs.

Tables of `2^16` and `2^20` slots fit in the L2 cache (150 KiB to 3 MiB).
Tables of `2^24` and `2^26` slots do not (37 to 186 MiB), and their numbers
are dominated by cache and TLB misses.

## Two ways to pair the implementations

This crate's slots are one bit wider than the reference's at the same
fingerprint length, so the two cannot have the same fingerprint length *and*
the same memory. Both pairings were measured.

| | this crate | reference | memory | false positive rate | load reached |
| --- | --- | --- | --- | --- | --- |
| **Equal memory** | `f = 10` | `f = 11` | equal within 1% | reference: half | 90.0% both |
| **Equal fingerprints** | `f = 10` | `f = 10` | reference: 5 to 7% less | equal | sparse: 90.0% both; dense: 90.0% and 92.7% |

Equal memory is the cleaner comparison of speed. With slots of the same
width, the same keys occupy almost exactly the same number of slots in both
tables, so both run at the same load.

At equal fingerprint length the same keys fill the reference's narrower slots
further in the dense workload: 92.7% instead of 90.0%. A quotient filter slows
down quickly as it fills, so the dense rows of that pairing measure the
reference under a heavier load than this crate, and overstate the difference.
The sparse rows are unaffected, since one key takes one slot in both.

## Results at equal memory

Reference with 11-bit fingerprints, this crate with 10. Median of three runs.

Time per operation in ns, this crate / reference:

| slots | workload | insert | point hit | point miss | range hit | range miss, 1 partition | range miss, 2 partitions | remove | reinsert |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2¹⁶ | sparse | 44 / 49 | 22 / 26 | 10 / 20 | 31 / 33 | 11 / 18 | 20 / 27 | 93 / 166 | 86 / 90 |
| 2¹⁶ | dense | 119 / 137 | 48 / 47 | 2.3 / 4.9 | 42 / 38 | 2.9 / 5.7 | 5.2 / 10 | 222 / 531 | 204 / 251 |
| 2²⁰ | sparse | 49 / 56 | 31 / 33 | 18 / 29 | 41 / 42 | 18 / 29 | 29 / 39 | 96 / 197 | 90 / 100 |
| 2²⁰ | dense | 136 / 154 | 56 / 63 | 4.0 / 6.9 | 51 / 51 | 4.3 / 8.1 | 8.5 / 14 | 248 / 612 | 231 / 272 |
| 2²⁴ | sparse | 90 / 111 | 60 / 64 | 30 / 54 | 69 / 86 | 34 / 56 | 48 / 75 | 197 / 517 | 189 / 234 |
| 2²⁴ | dense | 208 / 254 | 106 / 180 | 7.9 / 20 | 90 / 132 | 8.4 / 24 | 14 / 32 | 462 / 1767 | 452 / 566 |
| 2²⁶ | sparse | 108 / 125 | 77 / 72 | 48 / 60 | 92 / 97 | 47 / 62 | 74 / 85 | 247 / 621 | 244 / 275 |
| 2²⁶ | dense | 232 / 276 | 135 / 207 | 9.7 / 25 | 118 / 150 | 11 / 30 | 18 / 39 | 557 / 2218 | 505 / 664 |

Speed relative to the reference (reference time / this crate's time):

| slots | workload | insert | point hit | point miss | range hit | range miss, 1 partition | range miss, 2 partitions | remove | reinsert |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2¹⁶ | sparse | 1.11× | 1.21× | 1.91× | 1.05× | 1.66× | 1.38× | 1.79× | 1.05× |
| 2¹⁶ | dense | 1.15× | 0.98× | 2.13× | 0.91× | 1.97× | 1.98× | 2.39× | 1.23× |
| 2²⁰ | sparse | 1.13× | 1.08× | 1.60× | 1.02× | 1.59× | 1.32× | 2.06× | 1.11× |
| 2²⁰ | dense | 1.14× | 1.12× | 1.73× | 1.00× | 1.88× | 1.60× | 2.47× | 1.17× |
| 2²⁴ | sparse | 1.24× | 1.07× | 1.81× | 1.25× | 1.68× | 1.57× | 2.62× | 1.23× |
| 2²⁴ | dense | 1.22× | 1.70× | 2.51× | 1.48× | 2.82× | 2.32× | 3.82× | 1.25× |
| 2²⁶ | sparse | 1.15× | 0.95× | 1.26× | 1.05× | 1.30× | 1.14× | 2.51× | 1.13× |
| 2²⁶ | dense | 1.19× | 1.53× | 2.62× | 1.27× | 2.61× | 2.19× | 3.98× | 1.32× |

Load, space and false positive rate, this crate / reference:

| slots | workload | keys | load | slot bits | bits/key | point FPR | range FPR |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 2¹⁶ | sparse | 58,982 | 0.900 / 0.900 | 16 / 16 | 21.07 / 20.93 | 0.0017% / 0.0000% | 0.0237% / 0.0034% |
| 2¹⁶ | dense | 107,090 | 0.900 / 0.901 | 21 / 21 | 14.79 / 14.70 | 0.0000% / 0.0000% | 0.0037% / 0.0047% |
| 2²⁰ | sparse | 943,707 | 0.900 / 0.900 | 16 / 16 | 20.48 / 20.34 | 0.0023% / 0.0012% | 0.0254% / 0.0109% |
| 2²⁰ | dense | 1,713,402 | 0.900 / 0.900 | 21 / 21 | 14.37 / 14.29 | 0.0002% / 0.0002% | 0.0062% / 0.0025% |
| 2²⁴ | sparse | 15,099,293 | 0.900 / 0.900 | 16 / 16 | 20.33 / 20.19 | 0.0033% / 0.0014% | 0.0237% / 0.0118% |
| 2²⁴ | dense | 27,416,986 | 0.900 / 0.900 | 21 / 21 | 14.26 / 14.19 | 0.0001% / 0.0000% | 0.0050% / 0.0022% |
| 2²⁶ | sparse | 60,397,165 | 0.900 / 0.900 | 16 / 16 | 20.30 / 20.16 | 0.0027% / 0.0014% | 0.0220% / 0.0114% |
| 2²⁶ | dense | 109,666,112 | 0.900 / 0.900 | 21 / 21 | 14.24 / 14.17 | 0.0001% / 0.0001% | 0.0069% / 0.0025% |

Growth (this crate only), ns per stored key:

| slots | workload | expand |
| --- | --- | ---: |
| 2¹⁶ | sparse | 29.3 |
| 2¹⁶ | dense | 2.7 |
| 2²⁰ | sparse | 30.0 |
| 2²⁰ | dense | 2.6 |
| 2²⁴ | sparse | 29.7 |
| 2²⁴ | dense | 2.5 |
| 2²⁶ | sparse | 29.9 |
| 2²⁶ | dense | 2.7 |

## Results at equal fingerprint length

Both with 10-bit fingerprints. Median of five runs. In the dense rows the
reference is at 92.7% load and this crate at 90.0%; see
[above](#two-ways-to-pair-the-implementations).

Time per operation in ns, this crate / reference:

| slots | workload | insert | point hit | point miss | range hit | range miss, 1 partition | range miss, 2 partitions | remove | reinsert |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2¹⁶ | sparse | 45 / 48 | 23 / 27 | 11 / 18 | 31 / 33 | 11 / 19 | 20 / 26 | 93 / 169 | 87 / 91 |
| 2¹⁶ | dense | 122 / 147 | 49 / 54 | 2.2 / 5.4 | 43 / 45 | 3.1 / 6.1 | 5.4 / 11 | 224 / 748 | 208 / 291 |
| 2²⁰ | sparse | 49 / 54 | 32 / 34 | 18 / 29 | 42 / 42 | 18 / 30 | 30 / 38 | 98 / 196 | 92 / 99 |
| 2²⁰ | dense | 138 / 167 | 57 / 76 | 4.0 / 7.7 | 52 / 65 | 4.4 / 8.8 | 8.6 / 15 | 244 / 903 | 230 / 319 |
| 2²⁴ | sparse | 89 / 111 | 62 / 66 | 30 / 54 | 69 / 85 | 32 / 56 | 48 / 74 | 202 / 529 | 198 / 244 |
| 2²⁴ | dense | 213 / 276 | 109 / 228 | 7.6 / 24 | 95 / 170 | 8.6 / 27 | 14 / 37 | 482 / 4517 | 465 / 837 |
| 2²⁶ | sparse | 107 / 124 | 76 / 76 | 42 / 60 | 85 / 97 | 46 / 63 | 71 / 85 | 253 / 632 | 249 / 278 |
| 2²⁶ | dense | 236 / 293 | 131 / 251 | 9.2 / 28 | 118 / 191 | 12 / 32 | 17 / 43 | 518 / 6068 | 512 / 994 |

Speed relative to the reference (reference time / this crate's time):

| slots | workload | insert | point hit | point miss | range hit | range miss, 1 partition | range miss, 2 partitions | remove | reinsert |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2¹⁶ | sparse | 1.07× | 1.17× | 1.70× | 1.08× | 1.69× | 1.25× | 1.81× | 1.04× |
| 2¹⁶ | dense | 1.21× | 1.12× | 2.45× | 1.04× | 1.97× | 2.04× | 3.33× | 1.40× |
| 2²⁰ | sparse | 1.10× | 1.07× | 1.59× | 1.01× | 1.63× | 1.29× | 2.00× | 1.08× |
| 2²⁰ | dense | 1.21× | 1.35× | 1.93× | 1.27× | 2.00× | 1.72× | 3.69× | 1.39× |
| 2²⁴ | sparse | 1.24× | 1.06× | 1.77× | 1.23× | 1.76× | 1.54× | 2.63× | 1.23× |
| 2²⁴ | dense | 1.30× | 2.09× | 3.14× | 1.79× | 3.16× | 2.57× | 9.37× | 1.80× |
| 2²⁶ | sparse | 1.15× | 0.99× | 1.42× | 1.14× | 1.38× | 1.18× | 2.50× | 1.12× |
| 2²⁶ | dense | 1.24× | 1.92× | 2.99× | 1.62× | 2.69× | 2.51× | 11.72× | 1.94× |

Load, space and false positive rate, this crate / reference:

| slots | workload | keys | load | slot bits | bits/key | point FPR | range FPR |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 2¹⁶ | sparse | 58,982 | 0.900 / 0.900 | 16 / 15 | 21.07 / 19.77 | 0.0017% / 0.0000% | 0.0237% / 0.0085% |
| 2¹⁶ | dense | 107,090 | 0.900 / 0.928 | 21 / 20 | 14.79 / 14.07 | 0.0000% / 0.0000% | 0.0037% / 0.0056% |
| 2²⁰ | sparse | 943,707 | 0.900 / 0.900 | 16 / 15 | 20.48 / 19.21 | 0.0023% / 0.0029% | 0.0254% / 0.0228% |
| 2²⁰ | dense | 1,713,402 | 0.900 / 0.927 | 21 / 20 | 14.37 / 13.67 | 0.0002% / 0.0002% | 0.0062% / 0.0051% |
| 2²⁴ | sparse | 15,099,293 | 0.900 / 0.900 | 16 / 15 | 20.33 / 19.07 | 0.0033% / 0.0030% | 0.0237% / 0.0242% |
| 2²⁴ | dense | 27,416,986 | 0.900 / 0.927 | 21 / 20 | 14.26 / 13.57 | 0.0001% / 0.0001% | 0.0050% / 0.0046% |
| 2²⁶ | sparse | 60,397,165 | 0.900 / 0.900 | 16 / 15 | 20.30 / 19.05 | 0.0027% / 0.0026% | 0.0220% / 0.0223% |
| 2²⁶ | dense | 109,666,112 | 0.900 / 0.927 | 21 / 20 | 14.24 / 13.56 | 0.0001% / 0.0001% | 0.0069% / 0.0057% |

Growth (this crate only), ns per stored key:

| slots | workload | expand |
| --- | --- | ---: |
| 2¹⁶ | sparse | 29.6 |
| 2¹⁶ | dense | 2.8 |
| 2²⁰ | sparse | 30.2 |
| 2²⁰ | dense | 2.5 |
| 2²⁴ | sparse | 29.8 |
| 2²⁴ | dense | 2.7 |
| 2²⁶ | sparse | 29.9 |
| 2²⁶ | dense | 2.6 |

## Reading the results

The discussion uses the equal-memory numbers.

**One key per partition (`sparse`).** Inserts are 1.1 to 1.25 times as fast in
this crate and removes 1.8 to 2.6 times. Negative queries are 1.3 to 1.9 times
as fast in cache and 1.1 to 1.8 times beyond it. Positive queries are close:
point hits between 5% slower (`2^26`) and 20% faster (`2^16`), range hits
between 2% and 25% faster.

**Long keepsake boxes (`dense`).** In cache, inserts are 1.15 times as fast,
negative queries 1.6 to 2.1 times and removes 2.4 times. Positive queries are
level: at `2^20` point hits are 12% faster and range hits equal, and at `2^16`
the reference is 2% faster on point hits and 9% faster on range hits. Beyond the cache this crate
is ahead across the board: inserts 1.2 times, positive queries 1.3 to 1.7
times, negative queries 2.2 to 2.8 times, removes 3.8 to 4 times.

Some features of the numbers and where they come from on this crate's side
(the reference was not profiled, so this does not explain its side):

- **Negative queries are cheap, and cheapest in the dense workload.** A probe
  whose quotient has no run returns after reading one metadata word. In the
  dense workload only one quotient in sixteen has a run, so most probes end
  there: 2 to 11 ns for a single probe, even in a 186 MiB table, because the
  metadata is a tenth of the table and mostly stays in cache.
- **Dense inserts cost more than sparse ones** (119 against 44 ns in cache).
  Adding a memento to a box of 26 means shifting the tail cells behind it,
  and every other insert or so grows the box by a slot, which shifts the rest
  of the cluster.
- **Removes** shift the cluster back with one bulk bit-range move per array
  and edit tails in place. This is where the two implementations differ most.
- **Large tables.** Each lookup misses the cache on the metadata and again on
  the slots. This crate starts the slot load before it has finished with the
  metadata ([design.md](design.md#what-makes-it-fast)).
- **Growth** costs 30 ns per key when every key has its own slot and under
  3 ns per key in the dense workload, where boxes are copied as blocks of
  bits.

## Space and false positive rate

Per slot, this crate stores one more bit than the reference at the same
fingerprint length (the marker that makes fingerprint lengths variable) and
2.25 instead of 2.125 bits of metadata (16-bit instead of 8-bit block
offsets). That is 6.6% more memory with 16-bit slots and 5.1% more with 21-bit
slots: the narrower the slot, the more the extra bit weighs.

The reference can spend that bit on the fingerprint instead. With 11-bit
fingerprints its table is the same size as this crate's (0.5 to 0.7% smaller)
and its false positive rate is half:

| slots | workload | bits/key, this crate / reference | range FPR, this crate / reference |
| --- | --- | ---: | ---: |
| 2²⁰ | sparse | 20.48 / 20.34 | 0.0254% / 0.0109% |
| 2²⁰ | dense | 14.37 / 14.29 | 0.0062% / 0.0025% |
| 2²⁴ | sparse | 20.33 / 20.19 | 0.0237% / 0.0118% |
| 2²⁴ | dense | 14.26 / 14.19 | 0.0050% / 0.0022% |
| 2²⁶ | sparse | 20.30 / 20.16 | 0.0220% / 0.0114% |
| 2²⁶ | dense | 14.24 / 14.17 | 0.0069% / 0.0025% |

Put differently: for a given false positive rate, this crate needs about one
bit per slot more than the reference.

With equal fingerprints the measured rates agree within sampling noise, as
they should. (The `2^16` rows rest on about ten false positives each and say
little.) They also agree with what the structure predicts. In the sparse
workload a probe meets a matching fingerprint with probability
`load / 2^f = 0.9 / 1024`, and the colliding entry's single memento falls
inside the queried range about 27% of the time: 0.024%. In the dense workload
only one quotient in sixteen has an entry, but a colliding box almost always
has a memento in range: `1 / (16 · 1024)`, or 0.006%.

## What the two implementations offer

| | this crate | reference implementation |
| --- | --- | --- |
| Language | Rust, no dependencies | C |
| License | MIT or Apache-2.0 | GPL-3.0 |
| Platforms | any Rust target; tested on x86-64 Linux and arm64 macOS | x86-64 (inline assembly) |
| Insert, delete, point and range queries | yes | yes |
| Growth | doubling, up to `2^f` relative to the oldest entry | resizing |
| Bulk loading, merging, iteration over keys | no | yes |
| Internal locking | no (`&self` queries, `&mut self` updates) | optional spin locks |
| Machine-checked model | Lean 4 | no |

The reference implementation is the one evaluated in the paper, including
inside WiredTiger; this crate has not been used in a storage engine.

## Caveats

- **One machine, one architecture.** All numbers above are from an ARM
  processor. The reference was designed for x86-64, where it is built without
  the portability patch and where both implementations use `pdep` for
  `select`; relative performance there may differ. A [CI
  job](../.github/workflows/bench.yml) runs the same comparison at small table
  sizes on a GitHub-hosted x86-64 runner and writes its tables to the job
  summary. Shared runners are too noisy to quote numbers from, but the job
  shows whether the picture changes.
- **The machine was not idle.** Other CPU-bound processes were running during
  the measurement. Both implementations were measured alternately and are
  affected alike, and the in-cache numbers are stable, but absolute times for
  the `2^24` and `2^26` tables are likely pessimistic for both. The spread of
  a timing over repeated runs, (max − min) / median, had a median of 5 to 6%,
  a 90th percentile of 15 to 16% and a worst case of 55%.
- **Out-of-cache query times depend on the measuring loop.** They reflect how
  far the processor overlaps consecutive, independent lookups, which is
  sensitive to how the loop is compiled. Forcing the function that walks a
  run to be inlined into the loop made this crate's point hits at `2^24` 15%
  faster and its point misses 10% slower. The numbers above are for the code
  as it is.
- **Two synthetic workloads.** Real key distributions sit somewhere between
  `sparse` and `dense`. Queries are uniformly random, so every query of a
  large table misses the cache; a workload with locality would be faster for
  both implementations.
- **Fill-to-90% inserts.** The insert column averages over all load factors up
  to 90%. Inserting into a nearly full table is slower than that average, as
  the reinsert column shows.
- **Single-threaded.** Neither implementation was measured under concurrency.

## Reproducing

```bash
# this crate alone
cargo bench --bench throughput -- 16 20 24 26

# equal memory: the reference gets one more fingerprint bit
MEMENTO_REFERENCE_EXTRA_FP_BITS=1 MEMENTO_BENCH_RUNS=3 \
  ./scripts/bench-reference.sh 16 20 24 26 > equal-memory.txt
python3 scripts/bench-report.py equal-memory.txt

# equal fingerprint length
MEMENTO_BENCH_RUNS=5 ./scripts/bench-reference.sh 16 20 24 26 > equal-fingerprints.txt
python3 scripts/bench-report.py equal-fingerprints.txt
```

`bench-reference.sh` downloads and compiles third-party code: it clones the
reference at the pinned commit into `target/reference`, applies the
portability patch on non-x86 machines, compiles it together with the driver,
and runs both programs. Nothing from the reference is copied into this
repository. The `2^26` runs need a few gigabytes of memory and each round of
the whole sweep takes about ten minutes; `16 20` finishes in under a minute.

The raw output behind the tables above is in
[`benches/results/`](../benches/results).
