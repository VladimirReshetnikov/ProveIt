"""Reproduce structural operation counts, without wall-clock claims.

Run from any directory:
    python experiments/operation_counts.py

The CSV and JSON outputs are written next to this script.  All scenarios are
deterministic.  Small scenarios are also checked against the eager oracle;
the full correctness suite is separate in tests/test_cdfbridge.py.
"""

from __future__ import annotations

from dataclasses import asdict
from fractions import Fraction
from math import log2
from pathlib import Path
import csv
import json
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from cdfbridge import Arena, compare, eager_compare  # noqa: E402


def record(scenario, n, k, p, q, edit_allocations):
    before = p.arena.core_allocations
    result = compare(p, q)
    assert p.arena.core_allocations == before
    if n <= 1024:
        expected = eager_compare(p.arena.coordinates, p.weights(), q.weights())
        assert all(getattr(result, key) == value for key, value in expected.items())
    bound_shape = 1 if k == 0 else 1 + k * log2(1 + n / k)
    return {
        "scenario": scenario,
        "n": n,
        "k": k,
        "dense_scan_coordinates": n,
        "synchronization_visits": result.work.synchronization_visits,
        "proportional_blocks": result.work.proportional_blocks,
        "crossing_blocks": result.work.crossing_blocks,
        "crossing_visits": result.work.crossing_visits,
        "crossing_internal_nodes": result.work.crossing_internal_nodes,
        "total_visits": result.work.total_visits,
        "maximum_depth": result.work.maximum_depth,
        "edit_core_allocations": edit_allocations,
        "bound_shape_g": round(bound_shape, 6),
        "visits_over_g": round(result.work.total_visits / bound_shape, 6),
        "wasserstein1": str(result.wasserstein1),
        "kolmogorov_smirnov": str(result.kolmogorov_smirnov),
    }


def experiment():
    rows = []
    for exponent in [8, 10, 12, 14, 16]:
        n = 2**exponent
        arena = Arena(range(n))
        base = arena.build([1 + i % 7 for i in range(n)])

        before = arena.core_allocations
        scaled = base.global_scale(Fraction(9, 7))
        rows.append(record("global_scale", n, 0, base, scaled, arena.core_allocations - before))

        before = arena.core_allocations
        changed = base.scale(n // 3, 2 * n // 3, Fraction(3, 2))
        rows.append(record(
            "one_interval_scale", n, 1, base, changed, arena.core_allocations - before
        ))

        before = arena.core_allocations
        changed = base.scale(0, n // 2, 2)
        aligned = record(
            "aligned_prefix_scale", n, 1, base, changed, arena.core_allocations - before
        )
        assert aligned["synchronization_visits"] == 3
        assert aligned["crossing_visits"] == 0
        rows.append(aligned)

        before = arena.core_allocations
        p, q = base, base
        rng = random.Random(271828)
        for edit in range(8):
            lo = rng.randrange(n - 1)
            hi = rng.randrange(lo + 1, n + 1)
            if edit % 2:
                q = q.scale(lo, hi, Fraction(3, 2))
            else:
                p = p.scale(lo, hi, Fraction(2, 3))
        rows.append(record(
            "eight_branch_interval_scales", n, 8, p, q, arena.core_allocations - before
        ))

        # The totals are P=4n and Q=2n. Before the middle edit, the cumulative
        # difference after coordinate i is (3n/16 + 1/3 - i)/(4n). Its strict
        # crossing therefore lies inside the unchanged dyadic block [n/8,n/4),
        # of height log2(n)-3, and forces a genuinely growing shared descent.
        unit = arena.build([1] * n)
        before = arena.core_allocations
        p = unit.assign(0, Fraction(3 * n, 16) + Fraction(7, 3)).assign(
            n - 1, Fraction(45 * n, 16) - Fraction(1, 3)
        )
        q = unit.assign(n // 2 - 1, n + 1)
        crossing = record(
            "three_edits_with_interior_crossing", n, 3, p, q, arena.core_allocations - before
        )
        assert p.total == 4 * n and q.total == 2 * n
        assert crossing["crossing_internal_nodes"] == exponent - 3
        assert crossing["crossing_visits"] == 2 * (exponent - 3) + 1
        rows.append(crossing)

    n = 16384
    arena = Arena(range(n))
    base = arena.build([1 + i % 11 for i in range(n)])
    p, q = base, base
    indices = random.Random(314159).sample(range(n), 1024)
    before = arena.core_allocations
    rows.append(record("vary_point_edits", n, 0, p, q, 0))
    for edit, index in enumerate(indices, start=1):
        if edit % 2:
            p = p.assign(index, 30 + edit % 13)
        else:
            q = q.assign(index, 30 + edit % 13)
        if edit & (edit - 1) == 0:
            rows.append(record(
                "vary_point_edits", n, edit, p, q, arena.core_allocations - before
            ))

    # No sharing certificate between unrelated builds: the output honestly
    # exhibits the linear fallback.
    for n in [256, 1024, 4096]:
        arena = Arena(range(n))
        values = [1 + i % 7 for i in range(n)]
        p, q = arena.build(values), arena.build(values)
        rows.append(record("independent_equal_builds", n, n, p, q, 0))

    out = Path(__file__).resolve().parent
    with (out / "operation_counts.csv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    metadata = {
        "description": "Deterministic structural counts; not timings or bit-complexity measurements.",
        "work_counter": (
            "total_visits = synchronization_visits + crossing_visits; crossing roots "
            "are deliberately counted once in each traversal."
        ),
        "k_note": (
            "k counts non-global point or interval edits from the shared base. "
            "Pure whole-version scaling preserves the root core and is shown at k=0."
        ),
        "coordinate_model": "integer coordinates 0,...,n-1",
        "raw_weight_model": "exact Fraction weights; deterministic periodic initial weights",
        "records": rows,
    }
    (out / "operation_counts.json").write_text(json.dumps(metadata, indent=2) + "\n")
    print("scenario,n,k,dense_scan,total_visits,edit_core_allocations")
    for row in rows:
        print(",".join(str(row[key]) for key in [
            "scenario", "n", "k", "dense_scan_coordinates", "total_visits", "edit_core_allocations"
        ]))
    print("Wrote operation_counts.csv and operation_counts.json")


if __name__ == "__main__":
    experiment()
