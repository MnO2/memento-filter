# Lean model

A Lean 4 model of the Memento filter with machine-checked proofs, and an
executable built from the same definitions that the Rust tests compare the
implementation against. [docs/verification.md](../docs/verification.md)
explains what is proved and how it relates to the Rust code.

```bash
lake build                           # proofs and the memento-model executable
lake env lean Memento/Audit.lean     # axioms each headline theorem depends on
../scripts/check-lean.sh             # both, and fails on sorry or extra axioms
```

The toolchain is pinned in `lean-toolchain` and installed by
[elan](https://github.com/leanprover/elan). There are no dependencies.

| file | contents |
| --- | --- |
| `Memento/Basic.lean` | The prefix/memento split preserves order. |
| `Memento/Abstract.lean` | The filter as a multiset of entries; insert, remove, expand; the coverage invariant; no false negatives at the abstract level. |
| `Memento/Box.lean` | Keepsake boxes: the slot encoding, its parser, and the proof that parsing inverts encoding. |
| `Memento/Layout.lean` | Runs in a table with occupied and run-end bitmaps; rank/select finds them again. |
| `Memento/Filter.lean` | The canonical table of a state, probing it the way the implementation does, and the end-to-end theorems. |
| `Memento/Audit.lean` | `#print axioms` for the headline theorems. |
| `Main.lean` | The executable model: reads a script of operations, prints answers and table dumps. |

`Main.lean` documents the script format. To try it by hand:

```bash
printf 'P 4 8 6 1 256\nI 58\nI 60\nR 59 61\nR 53 57\nT\n' | .lake/build/bin/memento-model
```
