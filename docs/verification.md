# Verification

This document says what has been proved about the filter, about which
artifact, under which assumptions, and how the Rust code is connected to those
proofs. The short version:

- A **Lean 4 model** of the data structure is proved correct: no false
  negatives, and every positive answer is explained by a hash collision. The
  proofs cover the slot encoding and the rank/select lookup, not only an
  abstract set.
- The **Rust implementation is not proved**. It is tested to produce, after
  every operation, exactly the table and answers the Lean model defines, bit
  for bit.
- **Mutation testing** checks that those tests notice bugs.

- [What is proved](#what-is-proved)
- [The model](#the-model)
- [Assumptions](#assumptions)
- [How the Rust code is tied to the model](#how-the-rust-code-is-tied-to-the-model)
- [What is not covered](#what-is-not-covered)
- [Running it](#running-it)

## What is proved

The Lean development is in [`lean/`](../lean). It is plain Lean 4 with no
dependencies (no Mathlib), contains no `sorry`, and its theorems depend only on
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
`scripts/check-lean.sh` rebuilds it and checks both facts.

The two end results, as stated in
[`Memento/Filter.lean`](../lean/Memento/Filter.lean):

```lean
/-- No false negatives. After any sequence of insertions, deletions of
present keys and expansions, a range containing a stored key is reported. -/
theorem filter_no_false_negatives (P : Params) (hr : 0 < P.r) (q0 : Nat) (ops : List Op)
    {k lo hi : Nat} (hk : k ∈ (exec P q0 ops).2) (hlo : lo ≤ k) (hhi : k ≤ hi) :
    query P (exec P q0 ops).1 lo hi = true

/-- False positives are hash collisions. If the filter reports a range,
then some key `x` of the range collides with a stored key `k`: they have the
same memento, and their prefix hashes agree on `n` bits, where `n` is at least
the current number of quotient bits. -/
theorem filter_positive_is_collision (P : Params) (hr : 0 < P.r) (q0 : Nat) (ops : List Op)
    {lo hi : Nat} (hq : query P (exec P q0 ops).1 lo hi = true) :
    ∃ k ∈ (exec P q0 ops).2, ∃ x, lo ≤ x ∧ x ≤ hi ∧ x % 2 ^ P.r = k % 2 ^ P.r ∧
      ∃ n, (exec P q0 ops).1.q ≤ n ∧
        P.h (x / 2 ^ P.r) % 2 ^ n = P.h (k / 2 ^ P.r) % 2 ^ n
```

Here `exec P q0 ops` runs a list of operations on an empty filter with `q0`
quotient bits and returns the filter state together with the multiset of keys
it holds, and `query` answers from the *physical table* of that state: it
locates runs with rank and select, parses keepsake boxes out of slots, matches
variable-length fingerprints and searches the box.

They rest on these intermediate results:

| theorem | file | what it says |
| --- | --- | --- |
| `le_iff_lex` | `Basic` | Splitting keys into prefix and memento preserves order, so a range of keys is a range of (prefix, memento) pairs. |
| `rangeWith_probe_iff` | `Abstract` | Cutting a range query into per-partition probes is exact: it answers `true` iff some entry covers some key of the range. |
| `Tracks.insert`, `Tracks.remove` | `Abstract` | Inserting and deleting keep a one-to-one assignment of stored keys to entries that cover them. For deletion this holds because the matching entry with the *longest* fingerprint is removed. |
| `parseRun_encode` | `Box` | Parsing the slots of a run gives back exactly the boxes that were encoded, including tails packed across slot boundaries and the variable-length count. |
| `Box.query_eq` | `Box` | The shortcut "check minimum and maximum, then find the first tail memento `>= lo`" agrees with testing every memento. |
| `layout_run`, `layout_occ` | `Layout` | Reading a run back with rank/select over the occupied and run-end bitmaps returns the run that was laid out. |
| `match_iff` | `Filter` | A stored field matches a query's field iff the two hashes agree on the bits the entry still remembers. |
| `physProbe_table`, `query_iff` | `Filter` | Probing the canonical table of a state gives the abstract model's answer. |
| `filter_no_false_negatives_capped` | `Filter` | The same guarantee for queries with the cap on probes per query. |

## The model

The model has three layers, each in its own file.

**Abstract** ([`Abstract.lean`](../lean/Memento/Abstract.lean)). A filter state
is a number of quotient bits and a multiset of *entries*. An entry `(n, v, m)`
remembers the low `n` bits `v` of the hash of a key's prefix and the key's
memento `m`; it *covers* every key whose prefix hash agrees on those `n` bits
and whose memento is `m`. Inserting adds an entry with `q + f` hash bits.
Deleting removes the covering entry with the largest `n`. Expanding only
increments `q`: entries are unchanged, the split between quotient and
fingerprint moves.

**Encoding** ([`Box.lean`](../lean/Memento/Box.lean),
[`Layout.lean`](../lean/Memento/Layout.lean)). How the mementos of one box are
written into slots and read back, and how runs are placed in a table with
occupied and run-end bitmaps and found again.

**Physical filter** ([`Filter.lean`](../lean/Memento/Filter.lean)). `table P s`
is the *canonical table* of a state: entries grouped by quotient into runs,
within a run by field into boxes, boxes encoded into slots, runs laid out.
`physProbe` answers a probe from that table alone, the way the implementation
does. The theorems above connect it back to the abstract layer.

The same definitions are compiled into an executable,
[`memento-model`](../lean/Main.lean), which reads a script of operations and
prints the model's answers and its table. Everything in it that answers a
query or builds a table is a definition the theorems are about; only parsing,
printing and the concrete hash function are added.

## Assumptions

- **The hash function is arbitrary.** The theorems hold for any function from
  prefixes to natural numbers, so they do not depend on properties of
  MurmurHash3. For the same reason they say nothing about how *likely* a
  collision is.
- **Only present keys are deleted.** Deleting a key that was never inserted
  is outside the contract of any fingerprint filter. The model treats it as a
  no-op; the implementation may remove a colliding entry.
- **`memento_bits >= 1`** (`0 < P.r`), which the implementation enforces.
- **The model's table is unbounded.** It has no notion of running out of
  slots, so `Error::Full` is not modelled.
- **Numbers are unbounded.** The model works with natural numbers; the
  implementation with 64-bit words.

## How the Rust code is tied to the model

The proofs are about Lean definitions. The Rust code uses word-level bit
manipulation, block offsets and in-place edits that the model does not have,
and no tool has checked that it implements the model. That link is made by
testing, which is feasible to do tightly here because the table is
[canonical](design.md#canonical-form): for any state there is exactly one
right answer for every bit of the table, and the model computes it.

1. **Differential test against the Lean executable**
   ([`tests/lean_conformance.rs`](../tests/lean_conformance.rs)). A generated
   script of inserts, deletes, expansions, point and range queries and table
   dumps is run through `memento-model` and replayed on the Rust filter. The
   outputs must be equal line by line, including every slot value of every
   dump.
   - Sixteen scripts and the Lean outputs are committed under
     `tests/lean_vectors/`, so `cargo test` checks them without a Lean
     toolchain. They cover memento widths from 1 to 62 bits, fingerprints from
     1 to 23 bits, sparse, clustered and dense keys, and expansion.
   - With the Lean executable built, the same test generates fresh scripts
     and compares live. CI does this on every push.
2. **Randomized comparison with an independent Rust model**
   ([`tests/model.rs`](../tests/model.rs),
   [`tests/common/mod.rs`](../tests/common/mod.rs)). The reference model
   mirrors the Lean one and is deliberately naive: a list of entries, brute
   force queries, the table rebuilt from scratch. After every operation the
   test compares a point and a range query with the model's answers, including
   which ones are false positives. At short intervals it compares the whole
   table and runs the filter's own invariant checker. It covers what would be
   slow in the Lean executable: tens of thousands of operations per
   configuration, draining a filter back to an all-zero table, and a single
   box of 75 000 mementos, which exercises block offsets beyond 16 bits.
3. **Mutation testing**
   ([`scripts/mutation-test.py`](../scripts/mutation-test.py)). Thirty-seven
   hand-written bugs are injected into the filter one at a time: off-by-one
   errors in offset updates, tail shifts and range splitting, a wrong choice
   of entry on deletion, a missing sort on expansion, and so on. The tests
   above catch all of them.

## What is not covered

- **The Rust code is not formally verified.** That it maintains the canonical
  table is established by the tests above, not by proof.
- **The false positive *rate* is not formalized.** The proof shows that a
  false positive needs a hash collision of a certain length; the probability
  of one is checked statistically in [`tests/api.rs`](../tests/api.rs)
  (`false_positive_rate_matches_theory`).
- **`Error::Full`.** That a failed insert leaves the filter unchanged is
  tested, not proved.
- **Performance-only code paths** such as the early slot load cannot change
  results and are not modelled.
- **The trusted base** is the Lean kernel, the Lean compiler (for the
  executable model), the concrete hash function written once in Lean and once
  in Rust, and the test harness itself.

## Running it

```bash
cargo test                       # includes the committed Lean vectors
./scripts/check-lean.sh          # build the proofs, check for sorry and axioms
```

With the Lean development built (`check-lean.sh` or `cd lean && lake build`):

```bash
# live differential test with more generated scripts
MEMENTO_FUZZ_ROUNDS=40 cargo test --test lean_conformance live

# regenerate the committed vectors after changing the script generator
cargo test --test lean_conformance -- --ignored regenerate_golden_vectors

# mutation testing, a few minutes
python3 scripts/mutation-test.py
```

Lean is installed with [elan](https://github.com/leanprover/elan); the
toolchain version is pinned in `lean/lean-toolchain`.
