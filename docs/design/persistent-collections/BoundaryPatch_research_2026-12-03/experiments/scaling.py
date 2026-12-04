#!/usr/bin/env python3
"""Deterministic operation counts for BoundaryPatch.

Run from any directory with Python 3.10 or later. No timing comparison is
made. All literals are resolved before an operation is measured. Counters
are copied immediately after that edit, before any dense correctness oracle
or reporting traversal runs. The experiment measures this implementation;
it does not measure Durable7 or another implementation.
"""
from __future__ import annotations

import argparse
import csv
import json
from pathlib import Path
import sys
from typing import Callable


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from boundarypatch import Baseline, Version  # noqa: E402
from boundary_avl import Stats  # noqa: E402
import value_tree  # noqa: E402


WORKLOADS = (
    "whole_paint_0",
    "interior_paint_0",
    "aligned_copy_0_into_1",
    "interior_restore_after_paint_0",
    "whole_paint_absent_2",
)


def oracle_runs(bits: list[bool]) -> list[tuple[int, int]]:
    """Independent linear definition of maximal true intervals."""
    starts = [i for i, b in enumerate(bits) if b and (i == 0 or not bits[i - 1])]
    stops = [i + 1 for i, b in enumerate(bits) if b and (i + 1 == len(bits) or not bits[i + 1])]
    return list(zip(starts, stops))


def verify(version: Version, baseline: tuple[int, ...], expected: list[int]) -> None:
    """Dense checks are deliberately outside the measured edit."""
    actual = version.materialize()
    assert actual == expected
    dirty = [a != b for a, b in zip(expected, baseline)]
    runs = oracle_runs(dirty)
    assert version.dirty_count == sum(dirty)
    assert version.dirty_run_count == len(runs)
    assert list(version.dirty_runs()) == runs
    assert version.dirty_rank(len(baseline)) == sum(dirty)
    # Check representative internal ranks/selection independently.
    for endpoint in (0, len(baseline) // 5 + 1, len(baseline) // 2, 4 * len(baseline) // 5 - 3):
        assert version.dirty_rank(endpoint) == sum(dirty[:endpoint])
    positions = [i for i, b in enumerate(dirty) if b]
    if positions:
        for rank in sorted({0, len(positions) // 2, len(positions) - 1}):
            assert version.select_dirty(rank) == positions[rank]


def measure(n: int, exponent: int, name: str, start: int, stop: int,
            operation: Callable[[Stats], Version],
            expected: list[int], baseline: Baseline,
            shared_root: object | None = None) -> tuple[dict, Version]:
    stats = Stats()
    value_tree.reset_counters()
    result = operation(stats)
    # Freeze all counters BEFORE reading/materializing/verifying the result.
    mask_visits, mask_allocations = stats.visits, stats.allocations
    values = value_tree.counters().copy()
    root = result.dirty.root
    row = {
        "n": n,
        "log2_n": exponent,
        "workload": name,
        "start": start,
        "stop": stop,
        "range_length": stop - start,
        "dirty_count": result.dirty_count,
        "dirty_run_count": result.dirty_run_count,
        "boundary_count": 0 if root is None else root.size,
        "mask_visits": mask_visits,
        "mask_allocations": mask_allocations,
        "value_visits": values["visits"],
        "value_allocations": values["allocations"],
        "shares_prepared_template_root": int(shared_root is not None and root is shared_root),
        "template_boundaries_total": baseline.template_boundaries,
    }
    verify(result, baseline.values, expected)
    return row, result


def run(min_exp: int, max_exp: int) -> list[dict]:
    rows = []
    for exponent in range(min_exp, max_exp + 1):
        n = 1 << exponent
        baseline = Baseline.build((i & 1 for i in range(n)), alphabet_size=2)
        clean = baseline.initial()
        zero = baseline.paint_token(0)
        one = baseline.paint_token(1)
        absent = baseline.paint_token(2)
        left, right = n // 5 + 1, 4 * n // 5 - 3
        assert 0 <= left < right <= n

        row, all_zero = measure(
            n, exponent, WORKLOADS[0], 0, n,
            lambda s: clean.paint_with(0, n, zero, s), [0] * n,
            baseline, zero.mask.root,
        )
        assert row["boundary_count"] == n - 1
        assert row["mask_visits"] == row["mask_allocations"] == row["value_allocations"] == 0
        assert row["shares_prepared_template_root"] == 1
        rows.append(row)

        expected = list(baseline.values)
        expected[left:right] = [0] * (right - left)
        row, _ = measure(n, exponent, WORKLOADS[1], left, right,
                         lambda s: clean.paint_with(left, right, zero, s),
                         expected, baseline)
        rows.append(row)

        # Setup of the all-one target is excluded from the measured copy.
        all_one = clean.paint_with(0, n, one)
        expected = [1] * n
        expected[left:right] = [0] * (right - left)
        row, _ = measure(n, exponent, WORKLOADS[2], left, right,
                         lambda s: all_one.copy_from(all_zero, left, right, s),
                         expected, baseline)
        rows.append(row)

        expected = [0] * n
        expected[left:right] = baseline.values[left:right]
        row, _ = measure(n, exponent, WORKLOADS[3], left, right,
                         lambda s: all_zero.restore(left, right, s),
                         expected, baseline)
        rows.append(row)

        row, _ = measure(n, exponent, WORKLOADS[4], 0, n,
                         lambda s: clean.paint_with(0, n, absent, s),
                         [2] * n, baseline)
        assert row["dirty_count"] == n and row["dirty_run_count"] == 1
        assert row["boundary_count"] == row["mask_allocations"] == row["value_allocations"] == 0
        rows.append(row)

        # Retained inputs must still denote their original dense values.
        verify(clean, baseline.values, list(baseline.values))
        verify(all_zero, baseline.values, [0] * n)
        verify(all_one, baseline.values, [1] * n)
    return rows


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-exp", type=int, default=8)
    parser.add_argument("--max-exp", type=int, default=18)
    parser.add_argument("--output-dir", type=Path, default=ROOT / "results")
    args = parser.parse_args()
    if not 4 <= args.min_exp <= args.max_exp:
        parser.error("require 4 <= min-exp <= max-exp")
    rows = run(args.min_exp, args.max_exp)
    args.output_dir.mkdir(parents=True, exist_ok=True)
    csv_path = args.output_dir / "scaling.csv"
    with csv_path.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    summary = {
        "experiment": "deterministic structural operation counts",
        "baseline": "B[i] = i mod 2; Baseline.build(..., alphabet_size=2)",
        "prepared_literals": True,
        "counter_scope": "edit only; frozen before all independent dense checks",
        "timing_claim": None,
        "external_baseline_measurements": False,
        "sizes": [1 << e for e in range(args.min_exp, args.max_exp + 1)],
        "workloads": list(WORKLOADS),
        "rows": len(rows),
        "all_dense_oracles_passed": True,
        "largest_size_rows": [r for r in rows if r["log2_n"] == args.max_exp],
        "maximum_total_tree_allocations": max(r["mask_allocations"] + r["value_allocations"] for r in rows),
        "notes": [
            "mask visits may count a node repeatedly across primitive routines",
            "allocations count AVL mask nodes and Mixed value nodes, not version handles",
            "baseline construction and reusable literal preparation are outside the edit count",
            "enumeration and dense-oracle output scans are outside the edit count",
            "counts do not include garbage collection or immediate reclamation",
        ],
    }
    (args.output_dir / "scaling_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print("n       workload                         length dirty  runs   boundaries mask(v/a) value(v/a)")
    for r in rows:
        print(f"{r['n']:7d} {r['workload']:32s} {r['range_length']:6d} {r['dirty_count']:6d} "
              f"{r['dirty_run_count']:6d} {r['boundary_count']:10d} "
              f"{r['mask_visits']:4d}/{r['mask_allocations']:<4d} "
              f"{r['value_visits']:4d}/{r['value_allocations']:<4d}")
    print(f"Validated {len(rows)} measured edits; wrote {csv_path}")


if __name__ == "__main__":
    main()
