#!/bin/sh
# Benchmarks this crate against the authors' reference implementation of
# Memento filter on this machine, on identical keys and queries.
#
#   scripts/bench-reference.sh [log2 slots ...]        (default: 20 24)
#
# NOTE: this downloads third-party code. It clones
# https://github.com/n3slami/Memento_Filter (GPL-3.0) at a pinned commit into
# $MEMENTO_REFERENCE_DIR (default: target/reference) and compiles its
# src/memento.c and src/hashutil.c together with scripts/reference_bench.c.
# None of the reference's scripts are run.
#
# On x86-64 the reference is built as its own CMake file does (-msse4.2
# -D__SSE4_2_ -march=native). Elsewhere its x86 inline assembly is first
# replaced by compiler builtins, see scripts/reference_portable.py.
set -eu

ROOT=$(cd "$(dirname "$0")/.." && pwd)
WORK=${MEMENTO_REFERENCE_DIR:-$ROOT/target/reference}
COMMIT=ded520cebdabfb3f3d640d838c0aee44636453e2
CC=${CC:-cc}
[ $# -gt 0 ] || set -- 20 24

mkdir -p "$WORK"
if [ ! -d "$WORK/repo/.git" ]; then
  git clone --quiet https://github.com/n3slami/Memento_Filter "$WORK/repo"
fi
git -C "$WORK/repo" checkout --quiet "$COMMIT"

case $(uname -m) in
  x86_64 | amd64)
    SRC="$WORK/repo/src/memento.c"
    ARCH="-march=native -msse4.2 -D__SSE4_2_"
    ;;
  *)
    SRC="$WORK/memento_portable.c"
    python3 "$ROOT/scripts/reference_portable.py" "$WORK/repo/src/memento.c" "$SRC"
    ARCH="-mcpu=native"
    ;;
esac
# shellcheck disable=SC2086
$CC -O3 -ffast-math -flto -DNDEBUG $ARCH -w -I"$WORK/repo/include" \
  "$ROOT/scripts/reference_bench.c" "$SRC" "$WORK/repo/src/hashutil.c" -lm -o "$WORK/reference_bench"

RUSTFLAGS="-C target-cpu=native" cargo build --quiet --release --example compare \
  --manifest-path "$ROOT/Cargo.toml" --target-dir "$ROOT/target/native"
RUST="$ROOT/target/native/release/examples/compare"

for q in "$@"; do
  for workload in sparse dense; do
    rust=$("$RUST" "$q" "$workload")
    echo "$rust"
    keys=$(echo "$rust" | sed 's/.* keys=\([0-9]*\) .*/\1/')
    "$WORK/reference_bench" "$q" "$workload" "$keys" ${MEMENTO_REFERENCE_EXTRA_FP_BITS:-0}
  done
done
