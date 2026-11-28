#!/bin/sh
# Builds the Lean development and fails if any headline theorem depends on
# `sorry` or on an axiom beyond Lean's three standard ones.
set -eu
cd "$(dirname "$0")/../lean"

lake build

if grep -n -E '\b(sorry|admit)\b|^axiom ' Memento/Basic.lean Memento/Abstract.lean \
    Memento/Box.lean Memento/Layout.lean Memento/Filter.lean Main.lean; then
  echo "FAIL: found sorry / admit / axiom in the sources" >&2
  exit 1
fi

audit=$(lake env lean Memento/Audit.lean)
echo "$audit"
if echo "$audit" | grep -v -E "depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$" | grep -q .; then
  echo "FAIL: unexpected axioms" >&2
  exit 1
fi
echo "OK: all theorems checked, standard axioms only"
