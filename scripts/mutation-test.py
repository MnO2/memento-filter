#!/usr/bin/env python3
"""Mutation test for the filter (src/filter.rs and src/filter/).

Applies hand-picked bugs to a scratch copy of the crate, one at a time, and
checks that the test suite fails for each. A mutant that makes the tests hang
counts as caught; one that does not compile tests nothing and is reported as an
error. The unmodified crate is tested first and has to pass. Takes a few
minutes. Usage:

    python3 scripts/mutation-test.py [scratch-dir]

The scratch directory must be outside the repository; its subdirectory `crate`
is deleted and written again for every mutant.

`cargo fmt` must have been run first: the patterns match formatted source.
Every pattern must occur exactly once in the sources, so a refactoring that
moves or rewrites a mutated line makes this script fail loudly rather than
silently test nothing.
"""
import pathlib
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
TIMEOUT_SECONDS = 240
TESTS = ["model", "api", "alloc", "lean_conformance"]

# (name, original text, replacement). Each original must occur exactly once.
MUTANTS = [
    # insertion: block offsets, run-end bits, gap handling
    ("offsets", "for b in (q >> 6) + 1..=(e >> 6) {", "for b in (q >> 6) + 2..=(e >> 6) {"),
    ("offsets-second", "self.extend_spill(q, second);", ""),
    ("gap-clear", "zero_bits::<2, 1>(&mut self.meta, from, by);", ""),
    ("gap-second", "self.shift_right(first + 1, second, 1);", ""),
    ("grow-runend", "if pos == run_end {", "if false {"),
    ("new-run-pos", "let pos = q.max(self.runs_end(q));", "let pos = q;"),
    ("box-order", "if bx.phi > phi {\n                break;", "if bx.phi >= phi + 2 {\n                break;"),
    # small boxes
    ("to-multi-digits", "self.set_cell(tb, nd, mid);", "self.set_cell(tb, 1, mid);"),
    ("to-multi-max", "_ if m > bx.b => (bx.a, Some(bx.b), m),", ""),
    ("shrink-equal", "if lo < hi {\n            self.set_slot(bx.pos, head | lo);", "if lo <= hi {\n            self.set_slot(bx.pos, head | lo);"),
    ("shrink-min", "(mid, bx.a)\n", "(bx.b, bx.a)\n"),
    # tails
    ("add-digit", "self.set_cell(tb, nd - 1, big as u64);", "self.set_cell(tb, nd - 1, (big - 1) as u64);"),
    ("add-zero", "zero_bits::<1, 0>(&mut self.slots, at * w, delta * w);", ""),
    ("multi-add-min", "self.set_slot(bx.pos + 1, m);\n            (bx.b, 0)", "self.set_slot(bx.pos + 1, m);\n            (bx.b, c)"),
    ("remove-digit", "self.set_cell(tb, nd - 2, (big - 1) as u64);", "self.set_cell(tb, nd - 2, big as u64);"),
    ("multi-remove-1", "Kind::Multi if bx.count >= 2 =>", "Kind::Multi if bx.count >= 1 =>"),
    ("lower-bound", "if self.cell(tail_bit, nd + mid) < m {", "if self.cell(tail_bit, nd + mid) <= m {"),
    ("parse-pair", "if a < s1 {\n                    return BoxInfo", "if a <= s1 {\n                    return BoxInfo"),
    # navigation
    ("run-bounds-long", "q.max(self.runs_end(q - 1))", "q"),
    ("run-bounds-mask", "(1u64 << span) - 1", "(1u64 << span)"),
    ("big-offset", "self.big_offsets[&b]\n", "self.big_offsets[&b] + 1\n"),
    ("inc-offset", "if o < BIG_OFFSET - 1 {", "if o < BIG_OFFSET {"),
    # queries
    ("probe-tail", "if i < count && self.cell(tb, nd + i) <= hi {", "if i < count && self.cell(tb, nd + i) < hi {"),
    ("probe-max", "if lo <= s1 || m0 <= hi {", "if lo <= s1 {"),
    ("fp-age", "qf.wrapping_shl(phi.trailing_zeros())", "qf"),
    ("range-hi", "self.probe(p_hi, 0, hi & mmask)", "self.probe(p_hi, 0, mmask)"),
    ("range-lo", "self.probe(p_lo, lo & mmask, mmask)", "self.probe(p_lo, 0, mmask)"),
    ("range-cap", "if p_hi - p_lo >= self.cfg.max_range_probes {", "if p_hi - p_lo > self.cfg.max_range_probes {"),
    ("range-middle", "while p < p_hi {\n            if self.probe(p, 0, mmask) {", "while p + 1 < p_hi {\n            if self.probe(p, 0, mmask) {"),
    # deletion
    ("remove-longest", "bx.phi.trailing_zeros() < b.phi.trailing_zeros()", "bx.phi.trailing_zeros() > b.phi.trailing_zeros()"),
    ("rm-stop", "let t = self.pending(stop, false);", "let t = self.pending(stop, true);"),
    ("pending-spill", "return off - i + started;", "return off - i + started + 1;"),
    ("pending-ended", "started - ended\n", "started - ended + 1\n"),
    ("pending-mask", "(self.meta[b * 2 + 1] & ((1u64 << i) - 1)) >> off", "(self.meta[b * 2 + 1] & ((1u64 << i) - 1))"),
    ("pending-upto", "let upto = if inclusive {", "let upto = if !inclusive {"),
    ("rm-offsets", "for b in (q >> 6) + 1..=((stop - 1) >> 6) {", "for b in (q >> 6) + 1..=(stop >> 6) {"),
    ("rm-runend", "self.clear_runend(stop - 1);\n        if p == end - 1 {", "if p == end - 1 {"),
    ("rm-zero", "zero_bits::<1, 0>(&mut self.slots, (stop - 1) * w, w);", ""),
    ("rm-last", "if p > start {\n                self.set_runend(p - 1);", "if p > start + 1 {\n                self.set_runend(p - 1);"),
    ("rm-times", "for i in 0..t {\n            self.remove_slot(q, start, end - i, p);", "for i in 0..t {\n            self.remove_slot(q, start, end, p);"),
    # expansion
    ("expand-sort", "boxes.sort_unstable_by_key(|b| b.0);", ""),
    ("expand-phi", "let phi = ((bits >> 1) << (age + 2)) | (1 << (age + 1));", "let phi = ((bits >> 1) << (age + 1)) | (1 << age);"),
    ("exhausted-count", "usize::from(age + 1 == self.cfg.f)", "usize::from(age == self.cfg.f)"),
    ("exhausted-drop", "self.exhausted -= 1;", ""),
    ("quotient-limit", "return Err(Error::QuotientLimit);", "return Err(Error::Full);"),
    # parameters and accessors
    ("expand-threshold", "self.used >= self.expand_at", "self.used > self.expand_at"),
    ("max-load", "((nslots as f64) * cfg.max_load) as usize", "((nslots as f64) * 0.95) as usize"),
    ("max-load-kept", "Self::alloc(self.cfg, self.qbits + 1)", "Self::alloc(super::Config { max_load: 0.95, ..self.cfg }, self.qbits + 1)"),
    ("capacity-load", "self.capacity as f64 / self.cfg.max_load", "self.capacity as f64"),
    ("range-excluded", "match x.checked_add(1) {", "match Some(x).filter(|&x| x < u64::MAX) {"),
    ("memory-usage", "self.meta.len() * 8 + self.offsets.len() * 2 + self.slots.len() * 8", "self.slots.len() * 8"),
    # allocation
    ("alloc-trial", "trial.try_reserve_exact(n).ok()?;", ""),
]


def outcome(work: pathlib.Path, target: pathlib.Path) -> str:
    """Tests the crate in `work`: "passed", "failed", "hang" or "broken" (does not compile)."""
    cmd = ["cargo", "test", "--quiet", "--target-dir", str(target)]
    for test in TESTS:
        cmd += ["--test", test]
    if subprocess.run(cmd + ["--no-run"], cwd=work, capture_output=True).returncode != 0:
        return "broken"
    try:
        code = subprocess.run(cmd, cwd=work, capture_output=True, timeout=TIMEOUT_SECONDS).returncode
    except subprocess.TimeoutExpired:
        subprocess.run(["pkill", "-f", str(target / "debug" / "deps")])
        return "hang"
    return "failed" if code else "passed"


def fresh_copy(work: pathlib.Path) -> None:
    if work.exists():
        shutil.rmtree(work)
    shutil.copytree(ROOT, work, ignore=shutil.ignore_patterns("target", ".lake", ".git"))


def main() -> int:
    scratch = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp(prefix="memento-mut-")).resolve()
    work, target = scratch / "crate", scratch / "target"
    # Inside the repository, the copy would copy itself; around it, clearing the
    # copy would delete the repository.
    if work.is_relative_to(ROOT) or ROOT.is_relative_to(work):
        print(f"the scratch directory must be outside the repository: {scratch}")
        return 2
    sources = {path: path.read_text() for path in sorted((ROOT / "src").rglob("*.rs"))}
    # Where each pattern lives; it must occur exactly once across all files.
    homes, bad = {}, []
    for name, old, _ in MUTANTS:
        hits = [path for path, text in sources.items() for _ in range(text.count(old))]
        if len(hits) == 1:
            homes[name] = hits[0]
        else:
            bad.append(name)
    if bad:
        print("patterns that do not match exactly once:", bad)
        return 2
    # Every mutant would look caught if the tests failed for another reason.
    fresh_copy(work)
    baseline = outcome(work, target)
    if baseline != "passed":
        print(f"the unmodified crate does not pass its tests: {baseline}")
        return 2
    survivors, broken = [], []
    for name, old, new in MUTANTS:
        fresh_copy(work)
        home = homes[name]
        (work / home.relative_to(ROOT)).write_text(sources[home].replace(old, new))
        result = outcome(work, target)
        if result == "passed":
            survivors.append(name)
        elif result == "broken":
            broken.append(name)
        verdict = {"passed": "SURVIVED", "failed": "caught", "hang": "caught (hang)", "broken": "DOES NOT COMPILE"}
        print(f"{name:18} {verdict[result]}", flush=True)
    caught = len(MUTANTS) - len(survivors) - len(broken)
    print(f"{caught}/{len(MUTANTS)} mutants caught; survivors: {survivors}; not compiling: {broken}")
    return 1 if survivors or broken else 0


if __name__ == "__main__":
    sys.exit(main())
