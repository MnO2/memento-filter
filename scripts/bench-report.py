#!/usr/bin/env python3
"""Turns the output of scripts/bench-reference.sh into Markdown tables.

    python3 scripts/bench-report.py results.txt [more.txt ...]

Every cell is the median over the runs found in the input, written as
`this crate / reference`. Lines that are not benchmark results are ignored.
"""
import statistics
import sys

TIMES = [
    ("insert", "insert"),
    ("point_hit", "point hit"),
    ("point_miss", "point miss"),
    ("range_hit", "range hit"),
    ("range_miss1", "range miss, 1 partition"),
    ("range_miss2", "range miss, 2 partitions"),
    ("remove", "remove"),
    ("reinsert", "reinsert"),
]
SUPERSCRIPT = str.maketrans("0123456789", "⁰¹²³⁴⁵⁶⁷⁸⁹")


def parse(paths):
    """{(q, workload): {impl: {metric: [values]}}}"""
    runs = {}
    for path in paths:
        for line in open(path):
            fields = dict(part.split("=", 1) for part in line.split() if "=" in part)
            if "impl" not in fields or "workload" not in fields:
                continue
            cell = runs.setdefault((int(fields["q"]), fields["workload"]), {}).setdefault(fields["impl"], {})
            for name, value in fields.items():
                if name not in ("impl", "q", "workload"):
                    cell.setdefault(name, []).append(float(value))
    return runs


def median(cell, metric):
    return statistics.median(cell[metric])


def ns(value):
    """A time in ns: whole numbers, with one decimal below 10."""
    return f"{value:.1f}" if value < 10 else f"{value:.0f}"


def table(header, rows):
    print("| " + " | ".join(header) + " |")
    print("| --- | --- |" + " ---: |" * (len(header) - 2))
    for row in rows:
        print("| " + " | ".join(row) + " |")
    print()


def main():
    runs = parse(sys.argv[1:])
    if not runs:
        sys.exit("no benchmark lines found")
    configs = sorted(runs, key=lambda c: (c[0], c[1] != "sparse"))
    label = lambda q, workload: [f"2{str(q).translate(SUPERSCRIPT)}", workload]
    counts = {len(v) for cell in runs.values() for metrics in cell.values() for v in metrics.values()}
    print(f"Median of {min(counts)} run(s) per cell." if len(counts) == 1 else f"Median of {min(counts)}-{max(counts)} runs per cell.")
    print()

    print("Time per operation in ns, this crate / reference:\n")
    table(
        ["slots", "workload"] + [title for _, title in TIMES],
        [
            label(q, w) + [f"{ns(median(runs[q, w]['rust'], m))} / {ns(median(runs[q, w]['reference'], m))}" for m, _ in TIMES]
            for q, w in configs
        ],
    )

    print("Speed relative to the reference (reference time / this crate's time):\n")
    table(
        ["slots", "workload"] + [title for _, title in TIMES],
        [
            label(q, w) + [f"{median(runs[q, w]['reference'], m) / median(runs[q, w]['rust'], m):.2f}×" for m, _ in TIMES]
            for q, w in configs
        ],
    )

    print("Load, space and false positive rate, this crate / reference:\n")
    rows = []
    for q, w in configs:
        rust, ref = runs[q, w]["rust"], runs[q, w]["reference"]
        rows.append(
            label(q, w)
            + [
                f"{median(rust, 'keys'):,.0f}",
                f"{median(rust, 'load'):.3f} / {median(ref, 'load'):.3f}",
                f"{median(rust, 'slot_bits'):.0f} / {median(ref, 'slot_bits'):.0f}",
                f"{median(rust, 'bits_per_key'):.2f} / {median(ref, 'bits_per_key'):.2f}",
                f"{median(rust, 'fpr_point'):.4f}% / {median(ref, 'fpr_point'):.4f}%",
                f"{median(rust, 'fpr_range'):.4f}% / {median(ref, 'fpr_range'):.4f}%",
            ]
        )
    table(["slots", "workload", "keys", "load", "slot bits", "bits/key", "point FPR", "range FPR"], rows)

    print("Growth (this crate only), ns per stored key:\n")
    table(["slots", "workload", "expand"], [label(q, w) + [f"{median(runs[q, w]['rust'], 'expand'):.1f}"] for q, w in configs])

    # How much repeated runs of the same cell disagree.
    spreads = []
    for cell in runs.values():
        for metrics in cell.values():
            for metric, _ in TIMES:
                values = metrics[metric]
                if len(values) > 1:
                    spreads.append((max(values) - min(values)) / statistics.median(values))
    if spreads:
        spreads.sort()
        print(
            f"Run-to-run spread of a timing, (max - min) / median: "
            f"median {100 * statistics.median(spreads):.0f}%, "
            f"90th percentile {100 * spreads[int(0.9 * (len(spreads) - 1))]:.0f}%, "
            f"worst {100 * spreads[-1]:.0f}%."
        )


if __name__ == "__main__":
    main()
