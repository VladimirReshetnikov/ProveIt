"""Deterministic structural-work experiments; no wall-clock speedup claims.

All caps in the main replay experiment branch independently from one retained
parent.  All branch roots are retained until that size's experiment is done.
Run: python3 experiments/work_counts.py --output results
"""
from __future__ import annotations

import argparse
import csv
import gc
import json
import platform
import random
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from clampindex import Action, ClampIndex, Stats
from beats_baseline import Work, build, cap


def work(s):
    return sum(s.as_dict().values())


def run(output: Path, max_power: int):
    output.mkdir(parents=True, exist_ok=True)
    rows = []
    q = 16
    for power in range(6, max_power+1):
        n = 2**power
        xs = [v for i in range(1, n//2+1) for v in (-i, q+i)]
        build_stats = Stats()
        fast = ClampIndex.from_values(xs, stats=build_stats)
        baseline = build(xs)
        fast_branches, slow_branches = [], []
        hist_work = beats_work = hist_fresh = beats_fresh = 0
        max_fast = 0
        for ceiling in range(1, q+1):
            s = Stats(); b = Work()
            f = fast.transform_all(Action(hi=ceiling), stats=s)
            z = cap(baseline, ceiling, b)
            target = sum(min(x, ceiling) for x in xs)
            assert f.total == z.total == target
            assert b.visits == n-1
            fast_branches.append(f); slow_branches.append(z)
            hist_work += work(s); beats_work += b.visits+b.allocations
            hist_fresh += s.hist_allocations+s.outer_allocations
            beats_fresh += b.allocations
            max_fast = max(max_fast, work(s))
        assert fast.values() == xs
        rows.append({"operation": "branch_global_cap", "n": n, "operations": q,
                     "clampindex_work": hist_work, "beats_work": beats_work,
                     "clampindex_fresh_nodes": hist_fresh, "beats_fresh_nodes": beats_fresh,
                     "max_clampindex_work": max_fast,
                     "initial_hist_nodes": build_stats.hist_allocations})
        # A shuffled parent makes value tails cross many positional subtrees.
        data = list(range(n)); random.Random(12345+n).shuffle(data)
        transformed = ClampIndex.from_values(data).transform_all(Action(3, -n, lo=0, hi=n))
        actual = [min(n, max(0, 3*x-n)) for x in data]
        for opname in ["point_set_after_clip", "range_sum_after_clip", "range_count_after_clip", "range_quantile_after_clip"]:
            s = Stats()
            if opname == "point_set_after_clip":
                changed = transformed.set(n//3, 7*n, stats=s)
                assert changed.total == sum(actual)-actual[n//3]+7*n
            elif opname == "range_sum_after_clip":
                assert transformed.range_sum(n//3, n-n//5, stats=s) == sum(actual[n//3:n-n//5])
            elif opname == "range_count_after_clip":
                assert transformed.range_count_le(n//3, n-n//5, n//2, stats=s) == sum(x <= n//2 for x in actual[n//3:n-n//5])
            else:
                l, r = n//3, n-n//5
                assert transformed.range_quantile(l, r, (r-l)//2, stats=s) == sorted(actual[l:r])[(r-l)//2]
            rows.append({"operation": opname, "n": n, "operations": 1,
                         "clampindex_work": work(s), "beats_work": "",
                         "clampindex_fresh_nodes": s.hist_allocations+s.outer_allocations,
                         "beats_fresh_nodes": "", "max_clampindex_work": work(s),
                         "initial_hist_nodes": ""})
            if opname.startswith("range_"):
                assert s.hist_allocations == s.outer_allocations == 0
        print(f"n={n}: cap work/branch={hist_work/q:g}, beats={beats_work/q:g}", flush=True)
        del fast_branches, slow_branches, fast, baseline, transformed, changed
        gc.collect()
    with (output / "work_counts.csv").open("w", newline="") as fp:
        writer = csv.DictWriter(fp, fieldnames=list(rows[0]))
        writer.writeheader(); writer.writerows(rows)
    metadata = {"python": sys.version, "platform": platform.platform(),
                "replay_branches_per_size": q, "powers": [6, max_power],
                "metric": "sum of histogram/outer inspections and node allocations; baseline inspections plus node allocations",
                "note": "Different constant costs per event; these counts demonstrate growth, not wall-clock speedups.",
                "rows": len(rows), "all_oracle_checks": "passed"}
    (output / "experiment_metadata.json").write_text(json.dumps(metadata, indent=2)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=ROOT / "results")
    parser.add_argument("--max-power", type=int, default=15)
    args = parser.parse_args()
    run(args.output, args.max_power)
