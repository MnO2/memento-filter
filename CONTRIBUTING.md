# Contributing

Bug reports, questions and patches are welcome. This file describes how the
repository is checked, so that a change can be validated before it is sent.

## Checks

CI runs these on every push and pull request
([`.github/workflows/ci.yml`](.github/workflows/ci.yml)):

```bash
cargo fmt --check
cargo clippy --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --document-private-items
cargo test                 # unit tests, reference model, API, Lean vectors, doctests
cargo test --benches       # the benchmark, as a quick smoke run
./scripts/check-lean.sh    # Lean proofs: build, no sorry, standard axioms only
MEMENTO_REQUIRE_LEAN=1 cargo test --test lean_conformance   # live, against the Lean model
```

The tests also run on Rust 1.82, the minimum supported version, and on x86-64
with `-C target-cpu=x86-64-v3`, which enables the `pdep` implementation of
`select`.

Two more checks are run by hand because they take a few minutes:

```bash
python3 scripts/mutation-test.py        # every injected bug must be caught
./scripts/bench-reference.sh 20 24      # no performance regression
```

## Changing the filter

The filter's table is canonical: its bits are determined by what is stored
([docs/design.md](docs/design.md#canonical-form)). The tests rely on this and
compare whole tables, so a change to an update path that leaves a stray bit or
a stale offset somewhere fails quickly, usually in `tests/model.rs`, with the
seed and parameters of the failing run in the message.

- **A change to the slot encoding or the layout rules** has to be made in
  three places: the Rust filter (`src/filter/`), the Rust reference model
  (`tests/common/mod.rs`), and the Lean model (`lean/Memento/`), whose proofs
  then have to be repaired. Afterwards regenerate the committed vectors:

  ```bash
  cd lean && lake build && cd ..
  cargo test --test lean_conformance -- --ignored regenerate_golden_vectors
  ```

- **A change to an update or query path** should come with a mutant in
  `scripts/mutation-test.py` if it adds logic whose failure the existing
  mutants would not exercise. The script refuses to run if a pattern no longer
  matches the source exactly once, so it also has to be updated when a mutated
  line is rewritten.

- **A performance change** should be measured with
  `cargo bench --bench throughput` before and after, on a quiet machine, at a
  size that fits in cache (`16` or `20`) and one that does not (`24` or `26`).

## Style

- `cargo fmt` formatting, no Clippy warnings.
- No new dependencies and no new `unsafe` without a strong reason.
- Comments say why the code is the way it is, or state an invariant; they do
  not narrate what the next line does.
