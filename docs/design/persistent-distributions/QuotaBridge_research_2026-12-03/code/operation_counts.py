"""Reproducible operation counts for sparse quota changes.

Run: python3 operation_counts.py --output ../results/operation_counts.csv
This counts structural work and exact-CDF comparisons, not wall-clock
performance or a floating-point approximation to probability arithmetic.
"""

import argparse
import csv
from dataclasses import asdict
from math import log2
from pathlib import Path
from random import Random
from statistics import mean

from quota_bridge import BuildStats, build, sample, resize


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("../results/operation_counts.csv"))
    parser.add_argument("--trials", type=int, default=40)
    parser.add_argument("--sizes", type=int, nargs="+", default=[64, 128, 256, 512, 1024, 2048, 4096, 8192])
    args = parser.parse_args()
    generator = Random(314159265)
    rows = []
    for n in args.sizes:
        cap = min(n, 32)
        build_stats = BuildStats()
        index = build([1 + (37 * i) % 17 for i in range(n)], cap, stats=build_stats)
        for old_quota, new_quota in [(15, 16), (16, 15), (8, 16), (16, 8), (0, 16), (0, 32), (32, 0)]:
            if max(old_quota, new_quota) > cap:
                continue
            delta = abs(new_quota - old_quota)
            observations = []
            for _ in range(args.trials):
                old = sample(index, old_quota, generator)
                result = resize(index, old, new_quota, generator)
                observations.append(asdict(result.stats))
            normalization = delta * log2(1 + n / delta)
            rows.append({
                "n": n,
                "S": cap,
                "old_quota": old_quota,
                "new_quota": new_quota,
                "delta": delta,
                "trials": args.trials,
                "build_index_nodes": build_stats.index_nodes,
                "build_cdf_entries": build_stats.cdf_entries,
                "build_products_per_nS": build_stats.coefficient_products / (n * cap),
                "mean_visits": mean(item["visits"] for item in observations),
                "max_visits": max(item["visits"] for item in observations),
                "mean_cdf_comparisons": mean(item["cdf_comparisons"] for item in observations),
                "max_cdf_comparisons": max(item["cdf_comparisons"] for item in observations),
                "mean_allocations": mean(item["allocations"] for item in observations),
                "mean_random_draws": mean(item["random_draws"] for item in observations),
                "mean_work_over_delta_log": mean(item["visits"] + item["cdf_comparisons"] for item in observations) / normalization,
            })
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    print(f"Wrote {len(rows)} operation-count rows to {args.output}.")
    for row in rows:
        if row["old_quota"] == 15 and row["new_quota"] == 16:
            print(f"n={row['n']:5d}: visits={row['mean_visits']:.2f}; CDF comparisons={row['mean_cdf_comparisons']:.2f}; total / delta-log={row['mean_work_over_delta_log']:.3f}")


if __name__ == "__main__":
    main()
