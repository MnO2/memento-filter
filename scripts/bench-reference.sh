#!/bin/sh
# Benchmarks this crate against the authors' reference implementation of
# Memento filter on this machine, on identical keys and queries.
#
#   scripts/bench-reference.sh [log2 slots ...]        (default: 20 24)
#
# Prints one `name=value` line per run and implementation. For a table of
# medians over several runs:
#
#   MEMENTO_BENCH_RUNS=5 scripts/bench-reference.sh 16 20 24 26 > results.txt
#   python3 scripts/bench-report.py results.txt
#
# NOTE: this downloads third-party code. It clones
# https://github.com/n3slami/Memento_Filter (GPL-3.0) at a pinned commit into
# $MEMENTO_REFERENCE_DIR and compiles its src/memento.c and src/hashutil.c
# together with benches/reference/driver.c. None of the reference's scripts
# are run, and nothing is copied into this repository.
#
# On x86-64 the reference is built as its own CMake file builds it
# (-march=native -msse4.2 -D__SSE4_2_). Elsewhere its x86 inline assembly is
# first replaced by compiler builtins, see benches/reference/portable.py.
# This crate is built with -C target-cpu=native to match.
#
# Environment:
#   MEMENTO_BENCH_RUNS               repetitions of the whole sweep (default 1)
#   MEMENTO_REFERENCE_DIR            clone and build directory
#                                    (default target/reference)
#   MEMENTO_REFERENCE_EXTRA_FP_BITS  extra fingerprint bits for the reference
#                                    (default 0: equal fingerprint length.
#                                    1 makes its slots as wide as this
#                                    crate's: equal memory, the pairing
#                                    docs/benchmarks.md uses to compare speed)
#   CC                               C compiler (default cc)
set -eu

ROOT=$(cd "$(dirname "$0")/.." && pwd)
WORK=${MEMENTO_REFERENCE_DIR:-$ROOT/target/reference}
COMMIT=ded520cebdabfb3f3d640d838c0aee44636453e2
CC=${CC:-cc}
RUNS=${MEMENTO_BENCH_RUNS:-1}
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
    python3 "$ROOT/benches/reference/portable.py" "$WORK/repo/src/memento.c" "$SRC"
    ARCH="-mcpu=native"
    ;;
esac
# shellcheck disable=SC2086
$CC -O3 -ffast-math -flto -DNDEBUG $ARCH -w -I"$WORK/repo/include" \
  "$ROOT/benches/reference/driver.c" "$SRC" "$WORK/repo/src/hashutil.c" -lm -o "$WORK/driver"

rust() {
  RUSTFLAGS="-C target-cpu=native" cargo bench --quiet --bench throughput \
    --manifest-path "$ROOT/Cargo.toml" --target-dir "$ROOT/target/native" -- --raw "$@"
}
rust 8 sparse > /dev/null # build before timing anything

run=0
while [ "$run" -lt "$RUNS" ]; do
  run=$((run + 1))
  for q in "$@"; do
    for workload in sparse dense; do
      line=$(rust "$q" "$workload")
      echo "$line"
      keys=$(echo "$line" | sed 's/.* keys=\([0-9]*\) .*/\1/')
      "$WORK/driver" "$q" "$workload" "$keys" "${MEMENTO_REFERENCE_EXTRA_FP_BITS:-0}"
    done
  done
done
