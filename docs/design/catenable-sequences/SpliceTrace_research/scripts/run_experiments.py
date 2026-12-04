#!/usr/bin/env python3
"""Reproducible, deterministic workloads; optional timings are local evidence.

No input-sized hashing is used in the comparison implementation. This script
may use dictionaries for labels/JSON output, outside the proved data structure.
The explicit baseline enumerates both orders, computes inversions with a
Fenwick tree, LIS by patience sorting, scalar moments, and sorted movement
multisets. It does not intentionally expand a compact bridge into a slow tree.
"""

from __future__ import annotations

from bisect import bisect_left
import csv
import json
from pathlib import Path
import platform
import random
import statistics
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from splicetrace import (History, PairIndex, compile_bridge, counters, iter_runs,
                        reset_counters)


def materialize(version):
    return [run.start + run.step * t
            for run in iter_runs(version.root) for t in range(run.length)]


def explicit_baseline(a, b):
    n = a.n
    positions = [0] * n
    for i, item in enumerate(materialize(a)):
        positions[item] = i
    relative = [positions[item] for item in materialize(b)]
    tree = [0] * (n + 1)
    inversions = 0
    tails = []
    for seen, value in enumerate(relative):
        node = value
        smaller = 0
        while node:
            smaller += tree[node]
            node -= node & -node
        inversions += seen - smaller
        node = value + 1
        while node <= n:
            tree[node] += 1
            node += node & -node
        rank = bisect_left(tails, value)
        if rank == len(tails):
            tails.append(value)
        else:
            tails[rank] = value
    delta = [value - i for i, value in enumerate(relative)]
    absolute = list(map(abs, delta))
    return {
        "kendall": inversions, "lcs_length": len(tails),
        "ulam_distance": n - len(tails), "footrule": sum(absolute),
        "squared_displacement": sum(x*x for x in delta),
        "hamming": sum(x != 0 for x in delta),
        "max_abs_displacement": max(absolute, default=0),
    }, sorted(delta), sorted(absolute)


def scripted_branch(history, base, count, seed, grid=4096):
    rng = random.Random(seed)
    current = base
    unit = history.n // grid
    if unit < 1:
        raise ValueError("universe smaller than grid")
    for i in range(count):
        points = sorted(rng.sample(range(grid + 1), 3))
        l, m, r = [x * unit for x in points]
        if i % 3 == 0:
            current = history.reverse(current, l, r)
        else:
            current = history.transpose(current, l, m, r)
    return current


def pair(history, path_size, seed=108, grid=4096):
    left = scripted_branch(history, history.root, path_size // 2, seed, grid)
    right = scripted_branch(history, history.root,
                            path_size - path_size // 2, seed + 1, grid)
    return left, right


def compact(a, b):
    bridge = compile_bridge(a, b)
    return bridge, PairIndex(bridge.runs, bridge.n)


def timed(function, repetitions=3):
    durations = []
    answer = None
    for _ in range(repetitions):
        start = time.perf_counter()
        answer = function()
        durations.append(time.perf_counter() - start)
    return answer, statistics.median(durations)


def write_csv(name, rows):
    with (ROOT / "results" / name).open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def main():
    (ROOT / "results").mkdir(exist_ok=True)
    scale = []
    for exponent in (20, 30, 40, 59):
        history = History(2**exponent)
        a, b = pair(history, 64)
        reset_counters()
        bridge = compile_bridge(a, b)
        observed = counters()
        index = PairIndex(bridge.runs, bridge.n)
        assert index.signed_displacements.total == history.n
        scale.append({"n": history.n, "k": bridge.history_edges,
                      "runs": len(bridge.runs), **observed})
    assert all({k:v for k,v in row.items() if k != "n"}
               == {k:v for k,v in scale[0].items() if k != "n"} for row in scale)

    growth = []
    for k in (1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024):
        history = History(2**50)
        a, b = pair(history, k, grid=2**20)
        reset_counters()
        bridge = compile_bridge(a, b)
        observed = counters()
        index = PairIndex(bridge.runs, bridge.n)
        assert len(bridge.runs) <= 1 + 3*k
        growth.append({"n":history.n, "k":k, "runs":len(bridge.runs),
                       "signed_bins":len(index.signed_displacements.segments),
                       "absolute_bins":len(index.absolute_displacements.segments),
                       "prefix_bins":len(index.prefix_maxima.segments), **observed})

    history = History(65536)
    current = history.root
    rng = random.Random(8021)
    fragmentation = []
    step = 0
    for target in (0, 64, 256, 1024, 4096):
        while step < target:
            l, m, r = sorted(rng.sample(range(history.n + 1), 3))
            if step % 3 == 0:
                current = history.reverse(current, l, r)
            else:
                current = history.transpose(current, l, m, r)
            step += 1
        a = history.reverse(current, history.n // 8, 7 * history.n // 8)
        b = history.transpose(current, history.n // 4, history.n // 2,
                              3 * history.n // 4)
        base_runs = sum(1 for _ in iter_runs(current.root))
        reset_counters()
        bridge = compile_bridge(a, b)
        observed = counters()
        index = PairIndex(bridge.runs, bridge.n)
        explicit, signed, absolute = explicit_baseline(a, b)
        assert index.metrics() == explicit
        assert all(index.signed_displacements.kth(j) == signed[j]
                   for j in (0, history.n//2, history.n-1))
        fragmentation.append({"earlier_edits":target, "base_runs":base_runs,
                              "k":bridge.history_edges, "relative_runs":len(bridge.runs),
                              **observed})

    timings = []
    for exponent in (12, 14, 16, 18):
        history = History(2**exponent)
        a, b = pair(history, 32, grid=1024)
        (bridge, index), compact_time = timed(lambda: compact(a, b))
        (explicit, signed, absolute), explicit_time = timed(lambda: explicit_baseline(a, b))
        assert explicit == index.metrics()
        for j in (0, history.n//4, history.n//2, history.n-1):
            assert signed[j] == index.signed_displacements.kth(j)
            assert absolute[j] == index.absolute_displacements.kth(j)
        timings.append({"n":history.n, "k":bridge.history_edges,
                        "runs":len(bridge.runs), "compact_seconds":compact_time,
                        "explicit_seconds":explicit_time})

    data = {"seed_note":"Fixed seeds embedded in this script.",
            "python":platform.python_version(), "platform":platform.platform(),
            "timing_repetitions":3, "timing_statistic":"median",
            "fixed_k_scale":scale, "path_growth":growth,
            "old_fragmentation":fragmentation, "explicit_comparison":timings}
    (ROOT/"results"/"experiments.json").write_text(json.dumps(data,indent=2)+"\n")
    for name,rows in (("fixed_k_scale.csv",scale),("path_growth.csv",growth),
                      ("old_fragmentation.csv",fragmentation),("timings.csv",timings)):
        write_csv(name,rows)

    first=scale[0]
    lines=[r"\paragraph{Observed structural counts.}",
           "On the fixed 64-edge workload, all four symbolic population sizes "
           r"$2^{20},2^{30},2^{40},2^{59}$ produced exactly "
           f"{first['runs']} relative runs, {first['nodes_created']:,} cumulative "
           f"compiler node allocations, {first['split_calls']:,} split calls, "
           f"and {first['join_calls']:,} join calls. The intervals are scaled "
           "from the same integer grid, so this is a controlled structural "
           "comparison, not four unrelated random inputs.",
           r"\begin{table}[ht]\centering\small",
           r"\begin{tabular}{rrrrr}\toprule",
           r"Earlier edits & Stored base runs & Query path & Relative runs & Allocations\\\midrule"]
    for row in fragmentation:
        lines.append(f"{row['earlier_edits']:,} & {row['base_runs']:,} & "
                     f"{row['k']} & {row['relative_runs']} & {row['nodes_created']}"+r"\\")
    lines += [r"\bottomrule\end{tabular}",
              r"\caption{A two-edit comparison after increasingly fragmented common history, at $n=65{,}536$. The final column counts compiler allocations only.}\end{table}",
              r"\paragraph{Local timing observations.}",
              "The following medians are from three runs per case on Python "
              f"{platform.python_version()} in the provided execution environment. "
              "The explicit baseline materializes both orders, computes a "
              "Fenwick inversion count and patience-sorting LIS, calculates "
              "scalar moments, and sorts the two displacement multisets. "
              "It does not build the richer top-prefix index, making these "
              "measurements a conservative task comparison. They are not "
              "a claim about a tuned native implementation or memory bandwidth.",
              r"\begin{table}[ht]\centering\small",
              r"\begin{tabular}{rrrrr}\toprule",
              r"$n$ & $k$ & Runs & Compact index (ms) & Explicit baseline (ms)\\\midrule"]
    for row in timings:
        lines.append(f"{row['n']:,} & {row['k']} & {row['runs']} & "
                     f"{1000*row['compact_seconds']:.3f} & {1000*row['explicit_seconds']:.3f}"+r"\\")
    lines += [r"\bottomrule\end{tabular}",
              r"\caption{Observed comparison times; the machine-readable CSV and exact workload are included.}\end{table}",
              r"\begin{figure}[t]\centering",
              r"\includegraphics[width=0.95\linewidth]{../figures/scaling.pdf}",
              r"\caption{Structural work as recorded path length increases, and a separate explicit-input timing comparison. Both panels use generated workloads, not production traces.}\end{figure}"]
    (ROOT/"paper"/"results.tex").write_text("\n".join(lines)+"\n")
    print(json.dumps({"fixed_k_scale":scale,"old_fragmentation":fragmentation,
                      "timings":timings},indent=2))


if __name__=="__main__":
    main()
