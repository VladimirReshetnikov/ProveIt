"""Reproduce deterministic DriftTree work-count experiments.

Run from the package root: python3 src/experiments.py --output results
This compares structural work against an explicitly defined exact leaf-scan
baseline.  It does not benchmark Durable7 or claim wall-clock speedups.
"""

from __future__ import annotations

import argparse
import csv
import json
import random
from fractions import Fraction
from pathlib import Path

from drifttree import DriftArena


def run(exponents=(10, 12, 14, 16)):
    rows = []
    for exponent in exponents:
        n = 1 << exponent
        rng = random.Random(613 + n)
        values = [rng.randrange(-100000, 100001) for _ in range(n)]
        arena = DriftArena(n)
        base = arena.from_values(values)
        rebuilt = arena.from_values([x + 13 - 3 * i for i, x in enumerate(values)])
        lo, hi = n // 3 + 1, 2 * n // 3 - 1
        interval = base.add_affine(lo, hi, 31, -2)

        def compare(name, other, expected):
            arena.reset_work()
            pieces = base.affine_diff(other)
            work = arena.work.as_dict()
            actual = [piece.value(i) for piece in pieces for i in range(piece.start, piece.end)]
            assert actual == expected
            k = len(pieces) - 1 if n else 0
            rows.append({"n": n, "operation": name, "curvature_mismatches": k,
                         "output_pieces": len(pieces), **work,
                         "leaf_scan_input_reads": 2 * n})

        compare("independent_affine_rebuild", rebuilt, [13 - 3 * i for i in range(n)])
        compare("one_affine_interval", interval,
                [31 - 2 * i if lo <= i < hi else 0 for i in range(n)])

        cancelled = base
        for j in range(32):
            start = (j * 197 + 11) % n
            end = min(n, start + max(1, n // 4))
            cancelled = cancelled.add_affine(start, end, j + 1, -j)
            cancelled = cancelled.add_affine(start, end, -j - 1, j)
        assert cancelled.equal(base)
        compare("64_cancelled_edits", cancelled, [0] * n)

        arena.reset_work()
        blend = base.blend(interval, Fraction(2, 5))
        blend_work = arena.work.as_dict()
        assert blend.to_list() == [x + Fraction(2, 5) * (31 - 2 * i)
                                   if lo <= i < hi else x for i, x in enumerate(values)]
        rows.append({"n": n, "operation": "blend_four_events", "curvature_mismatches": 4,
                     "output_pieces": "array", **blend_work,
                     "leaf_scan_input_reads": 2 * n})

        crossing = base.add_trend(-n // 2, 1)
        arena.reset_work()
        minimum = base.pointwise_min(crossing)
        minimum_work = arena.work.as_dict()
        assert minimum.to_list() == [x + min(0, i - n // 2) for i, x in enumerate(values)]
        rows.append({"n": n, "operation": "min_one_trend_crossing", "curvature_mismatches": 0,
                     "output_pieces": "array", **minimum_work,
                     "leaf_scan_input_reads": 2 * n})

        for switches in (4, 16, 64):
            cuts = [(i * n) // (switches + 1) for i in range(switches + 2)]
            selection = [(a, b, j % 2) for j, (a, b) in enumerate(zip(cuts, cuts[1:]))]
            arena.reset_work()
            selected = arena.select([base, rebuilt], selection)
            selected_work = arena.work.as_dict()
            expected = [values[i] + ((13 - 3 * i) if label else 0)
                        for a, b, label in selection for i in range(a, b)]
            assert selected.to_list() == expected
            rows.append({"n": n, "operation": f"batch_select_{switches}_switches",
                         "curvature_mismatches": "not_applicable", "output_pieces": "array",
                         **selected_work, "leaf_scan_input_reads": n})
    return rows


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path("results"))
    parser.add_argument("--max-exponent", type=int, default=16)
    args = parser.parse_args()
    rows = run(tuple(i for i in (10, 12, 14, 16) if i <= args.max_exponent))
    args.output.mkdir(parents=True, exist_ok=True)
    json_path, csv_path = args.output / "work_counts.json", args.output / "work_counts.csv"
    json_path.write_text(json.dumps({
        "method": "Exact deterministic structural-work probes; not a timing benchmark.",
        "baseline": "A complete leaf scan reads both length-n arrays (2n input entries).",
        "seed": "random.Random(613+n)",
        "rows": rows,
    }, indent=2) + "\n")
    with csv_path.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    print(json.dumps({"experiments": len(rows), "csv": str(csv_path), "json": str(json_path)}))
    for row in rows:
        print(f"n={row['n']:6d} {row['operation']:30s} visits={row['node_visits']:5d} "
              f"intern={row['interner_calls']:4d} new={row['nodes_created']:4d}")


if __name__ == "__main__":
    main()
