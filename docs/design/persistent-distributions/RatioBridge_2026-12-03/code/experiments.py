"""Structural scaling experiments; wall times are secondary descriptive data.

The dense baseline receives the same persistent roots and computes exact TV
by enumerating and normalizing their weights. Initial root construction is
excluded from both pair-preparation timings. No sampling speedup over the
constant-expected-oracle generic coupling algorithm is claimed.
"""
from __future__ import annotations
import argparse
import csv
from dataclasses import asdict
from fractions import Fraction as F
import gc
import json
import math
from pathlib import Path
import platform
import random
import statistics
import time

from ratio_bridge import RatioBridge, Stats, WeightTree

ROOT = Path(__file__).resolve().parents[1]


def dense_tv(p, q):
    """Exact full-coordinate comparison with no precomputed pair information."""
    a, b = p.to_list(), q.to_list()
    wa, wb = sum(a, F(0)), sum(b, F(0))
    return sum((abs(x / wa - y / wb) for x, y in zip(a, b)), F(0)) / 2


def measured(call, repeats):
    samples = []
    answer = None
    for _ in range(repeats):
        start = time.perf_counter()
        answer = call()
        samples.append(time.perf_counter() - start)
    return answer, statistics.median(samples)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--quick", action="store_true")
    args = parser.parse_args()
    sizes = [256, 1024, 4096, 16384] if args.quick else [256, 1024, 4096, 16384, 65536, 262144]
    rows = []
    for n in sizes:
        p = WeightTree(1 + (13 * i) % 17 for i in range(n)).initial
        update_stats = Stats()
        q = p.scale(n // 3, 2 * n // 3 + 1, 2, update_stats)
        compare_stats = Stats()
        bridge = RatioBridge(p, q, compare_stats)
        _, bridge_seconds = measured(lambda: RatioBridge(p, q), 5)
        result, dense_seconds = measured(lambda: dense_tv(p, q), 1 if args.quick else 3)
        assert result == bridge.tv and bridge.run_count == 3
        rows.append(dict(workload="one_interval", n=n, k=1,
                         compare_visits=compare_stats.compare_visits,
                         frontier_blocks=compare_stats.frontier_blocks,
                         runs=bridge.run_count, dense_coordinates=n,
                         update_visits=update_stats.update_visits,
                         new_cores=update_stats.core_allocations,
                         history_envelope=1 + math.log2(1+n),
                         bridge_seconds=bridge_seconds, dense_seconds=dense_seconds,
                         tv=str(bridge.tv)))
        print(f"one interval: n={n}, visited={compare_stats.compare_visits}, runs={bridge.run_count}", flush=True)
        del p, q, bridge
        gc.collect()

    n = 16384 if args.quick else 65536
    base = WeightTree([1] * n).initial
    rng = random.Random(20261203)
    for k in ([1, 4, 16, 64, 256] if args.quick else [1, 4, 16, 64, 256, 1024, 4096]):
        p = q = base
        updates = Stats()
        for number, coordinate in enumerate(rng.sample(range(n), k)):
            if number % 2:
                q = q.set(coordinate, 3, updates)
            else:
                p = p.set(coordinate, 2, updates)
        stats = Stats()
        bridge = RatioBridge(p, q, stats)
        assert bridge.run_count <= min(n, 2*k+1)
        assert bridge.tv == dense_tv(p, q)
        rows.append(dict(workload="point_history", n=n, k=k,
                         compare_visits=stats.compare_visits,
                         frontier_blocks=stats.frontier_blocks, runs=bridge.run_count,
                         dense_coordinates=n, update_visits=updates.update_visits,
                         new_cores=updates.core_allocations,
                         history_envelope=1+k*math.log2(1+n/k),
                         bridge_seconds="", dense_seconds="", tv=str(bridge.tv)))
        print(f"point history: k={k}, visited={stats.compare_visits}, runs={bridge.run_count}", flush=True)

    for k in [1, 4, 16, 64, 256]:
        if args.quick and k > 64:
            break
        p = q = base
        updates = Stats()
        for number in range(k):
            a, b = sorted(rng.sample(range(n+1), 2))
            factor = F(2) if number % 3 else F(1, 2)
            if number % 2:
                q = q.scale(a, b, factor, updates)
            else:
                p = p.scale(a, b, factor, updates)
        stats = Stats()
        bridge = RatioBridge(p, q, stats)
        assert bridge.run_count <= min(n, 2*k+1)
        assert bridge.tv == dense_tv(p, q)
        rows.append(dict(workload="range_history", n=n, k=k,
                         compare_visits=stats.compare_visits,
                         frontier_blocks=stats.frontier_blocks, runs=bridge.run_count,
                         dense_coordinates=n, update_visits=updates.update_visits,
                         new_cores=updates.core_allocations,
                         history_envelope=1+k*math.log2(1+n/k),
                         bridge_seconds="", dense_seconds="", tv=str(bridge.tv)))
        print(f"range history: k={k}, visited={stats.compare_visits}, runs={bridge.run_count}", flush=True)

    global_stats = Stats()
    global_bridge = RatioBridge(base, base.scale(0, n, 7), global_stats)
    assert global_stats.compare_visits == 1 and global_bridge.run_count == 1 and global_bridge.tv == 0
    independent_n = 4096
    stats = Stats()
    independent = RatioBridge(WeightTree([1]*independent_n).initial,
                              WeightTree([1]*independent_n).initial, stats)
    assert independent.tv == 0 and independent.run_count == 1
    assert stats.compare_visits == 2*independent_n-1

    rare = RatioBridge(base, base.set(0, 2))
    expected_delta = F(n-1, n*(n+1))
    assert rare.tv == expected_delta
    rare_stats = Stats()
    for _ in range(128):
        assert rare.sample_q_residual(rng, rare_stats) == 0

    results = ROOT / "results"
    results.mkdir(exist_ok=True)
    with (results / "measurements.csv").open("w", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    metadata = {
        "python": platform.python_version(), "platform": platform.platform(),
        "seed": 20261203, "quick": args.quick,
        "timing_policy": "Median of 5 pair builds and 3 dense scans (1 in quick mode), excluding initial marginal construction. Exact Fraction arithmetic; no microbenchmark speed claim generalizes beyond this implementation.",
        "one_interval_largest": rows[len(sizes)-1],
        "global_scaling": {"n": n, "compare_visits": global_stats.compare_visits, "runs": global_bridge.run_count},
        "unshared_equal": {"n": independent_n, "compare_visits": stats.compare_visits, "runs": independent.run_count, "tv": str(independent.tv)},
        "rare_residual": {"n": n, "delta": str(rare.tv),
                          "expected_black_box_residual_proposals": str(1/rare.tv),
                          "samples": 128, "direct_sample_steps": rare_stats.sample_steps,
                          "steps_per_direct_sample": rare_stats.sample_steps/128,
                          "run_search_steps_per_sample": rare_stats.run_search_steps/128},
        "rows": rows,
    }
    (results / "experiments.json").write_text(json.dumps(metadata, indent=2)+"\n")
    print("Wrote measurements.csv and experiments.json", flush=True)


if __name__ == "__main__":
    main()
