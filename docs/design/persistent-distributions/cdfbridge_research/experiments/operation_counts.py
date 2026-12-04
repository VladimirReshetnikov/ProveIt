"""Deterministic structural operation counts; no timing-based speedup claims."""
from __future__ import annotations

import csv
import gc
import json
import math
import sys
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
from cdfbridge import Arena, Counters, compare  # noqa: E402


def benchmark(max_power=16):
    rows = []
    for power in range(8, max_power + 1):
        n = 1 << power
        arena = Arena(range(n))
        weights = [i % 17 + 1 for i in range(n)]
        base = arena.build(weights)

        def record(kind, k, p, q, endpoints, allocations=0):
            index = compare(p, q)
            expect_stats = Counters()
            ev = index.potential_expectation(base, stats=expect_stats)
            b = len({i for i in endpoints if 0 < i < n})
            bound_scale = 1.0 if k == 0 else 1 + k * math.log2(1 + n / k)
            rows.append({
                "n": n, "workload": kind, "k": k, "distinct_boundaries": b,
                "compare_visits": index.counters["compare_visits"],
                "mismatched_expansions": index.counters["mismatched_expansions"],
                "crossing_expansions": index.counters["crossing_expansions"],
                "certified_blocks": index.counters["certified_blocks"],
                "retained_blocks": len(index.blocks),
                "dual_expectation_visits": expect_stats.query_visits,
                "allocated_update_cores": allocations,
                "g_n_k": f"{bound_scale:.9f}",
                "visits_over_g": f"{index.counters['compare_visits'] / bound_scale:.9f}",
                "w1": str(index.w1), "ks": str(index.ks),
                "cramer_squared": str(index.cramer_squared),
                "base_potential_expectation": str(ev),
            })

        record("identical", 0, base, base, ())
        q = base
        for _ in range(64):
            q = q.scale_all(F(3, 2))
        record("global_scalings", 64, base, q, ())
        stats = Counters()
        lo, hi = n // 3, 2 * n // 3
        q = base.scale_interval(lo, hi, 2, stats=stats)
        record("single_interval", 1, base, q, (lo, hi), stats.core_allocations)
        stats = Counters()
        i = n // 2
        q = base.point_assign(i, weights[i] + 1, stats=stats)
        record("single_point", 1, base, q, (i, i + 1), stats.core_allocations)
        for k in (4, 16, 64):
            for clustered in (False, True):
                versions = [base, base]
                endpoints = set()
                stats = Counters()
                for j in range(k):
                    branch = j % 2
                    if clustered:
                        width = max(2, n // 32)
                        i = n // 2 + (j * 7) % width
                    else:
                        i = ((j + 1) * n) // (k + 1)
                    versions[branch] = versions[branch].point_assign(
                        i, F(weights[i] * (j % 5 + 2), j % 3 + 1), stats=stats)
                    endpoints.update((i, i + 1))
                record("clustered_points" if clustered else "dispersed_points",
                       k, versions[0], versions[1], endpoints, stats.core_allocations)
        if power <= 12:
            independent = arena.build(weights)
            # k=-1 denotes no asserted common construction history.
            index = compare(base, independent)
            rows.append({
                "n": n, "workload": "independently_built_equal", "k": -1,
                "distinct_boundaries": "NA", "compare_visits": index.counters["compare_visits"],
                "mismatched_expansions": index.counters["mismatched_expansions"],
                "crossing_expansions": index.counters["crossing_expansions"],
                "certified_blocks": index.counters["certified_blocks"],
                "retained_blocks": len(index.blocks), "dual_expectation_visits": 1,
                "allocated_update_cores": "NA", "g_n_k": "NA", "visits_over_g": "NA",
                "w1": str(index.w1), "ks": str(index.ks),
                "cramer_squared": str(index.cramer_squared),
                "base_potential_expectation": str(index.potential_expectation(base)),
            })
        print(f"completed n={n}; {len(rows)} cumulative rows", flush=True)
        del arena, base, q
        gc.collect()

    output = ROOT / "experiments" / "operation_counts.csv"
    with output.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    summary = {
        "rows": len(rows), "min_n": 256, "max_n": 1 << max_power,
        "model": "exact Fraction arithmetic; structural node visits, no wall-clock speedup",
        "single_interval": [r for r in rows if r["workload"] == "single_interval"],
        "largest_n": [r for r in rows if r["n"] == 1 << max_power],
    }
    (ROOT / "experiments" / "operation_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    return rows


def example():
    xs = list(range(8))
    arena = Arena(xs)
    p = arena.build(range(1, 9))
    q = p.scale_interval(2, 6, 2)
    z = compare(p, q)
    out = {
        "coordinates": xs,
        "raw_p": [str(v) for v in p.materialize()],
        "raw_q": [str(v) for v in q.materialize()],
        "p": [str(v / p.total) for v in p.materialize()],
        "q": [str(v / q.total) for v in q.materialize()],
        "cdf_gap": [str(z.cdf_gap(x)) for x in xs],
        "integrated_gap": [str(z.integrated_gap(x)) for x in xs],
        "potential": [str(z.potential(x)) for x in xs],
        "w1": str(z.w1), "ks": str(z.ks),
        "cramer_squared": str(z.cramer_squared),
        "total_integrated_gap": str(z.total_integrated_gap),
        "p_le_st_q": z.p_le_st_q, "p_le_cx_q": z.p_le_cx_q,
        "blocks": [{"left": str(b.left), "right": str(b.right), "sign": b.sign,
                    "potential_left": str(b.potential_left),
                    "potential_right": str(b.potential_right)} for b in z.blocks],
        "counters": z.counters,
    }
    (ROOT / "experiments" / "example.json").write_text(json.dumps(out, indent=2) + "\n")
    return out


if __name__ == "__main__":
    max_power = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    if not 8 <= max_power <= 20:
        raise SystemExit("max_power must lie between 8 and 20")
    benchmark(max_power)
    print(json.dumps(example(), indent=2))
