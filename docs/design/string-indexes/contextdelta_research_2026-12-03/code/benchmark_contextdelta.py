"""Reproducible operation counts and measured CPython timings.

No timing is used to infer the theorem. The exact visit counts illustrate its
mechanism. Each row uses a fresh arena. Build and update times are cold; query
times are the median of 31 executions after the versions have been built.
"""

from __future__ import annotations

import argparse
import bisect
import csv
import json
import platform
from pathlib import Path
import statistics
import sys
import time

from contextdelta import ContextArena, QueryStats, quote_machine
from dense_oracle import compare as dense_compare


def measured_median(call, repetitions=31):
    timings = []
    result = None
    for _ in range(repetitions):
        start = time.perf_counter_ns()
        result = call()
        timings.append(time.perf_counter_ns() - start)
    return result, statistics.median(timings)


def benchmark_row(exponent, k, distinct_contexts=False):
    n = 1 << exponent
    arena = ContextArena(quote_machine())
    a = [0] * n
    began = time.perf_counter_ns()
    left = arena.build(a)
    build_ns = time.perf_counter_ns() - began
    before = arena.allocation_stats()
    right, b = left, list(a)
    began = time.perf_counter_ns()
    for i in range(k):
        position = i*n//k
        b[position] = 1
        right = arena.update(right, position, 1)
    update_ns = time.perf_counter_ns() - began
    after = arena.allocation_stats()
    q = int(distinct_contexts)
    view, prepare_ns = measured_median(lambda: arena.prepare(left, right, 0, q))
    expected, final_a, final_b = dense_compare(
        arena.machine.transitions, arena.machine.outputs, a, b, 0, q)
    assert view.count == len(expected)
    assert view.final_left_state == final_a and view.final_right_state == final_b
    rank_stats = QueryStats()
    rank_endpoint = n//3
    rank_value = view.rank(rank_endpoint, rank_stats)
    assert rank_value == bisect.bisect_left(expected, rank_endpoint)
    _, rank_ns = measured_median(lambda: view.rank(rank_endpoint))
    select_stats = QueryStats()
    if view.count:
        ordinal = view.count//2
        select_value = view.select(ordinal, select_stats)
        assert select_value == expected[ordinal]
        _, select_ns = measured_median(lambda: view.select(ordinal))
    else:
        select_ns = 0
    run_stats = QueryStats()
    runs = view.runs(run_stats)
    assert sum(end-start for start, end in runs) == len(expected)
    assert all(expected[bisect.bisect_left(expected, start)] == start for start, _ in runs)
    _, runs_ns = measured_median(view.runs)
    if k == 1:
        assert view.count == n - 1
        assert view.stats.pair_visits == 2*exponent + 1
    if k == 0:
        assert view.stats.pair_visits == 1
    return {"n": n, "log2_n": exponent, "source_hamming": k,
            "different_initial_states": int(distinct_contexts),
            "output_hamming": view.count,
            **view.stats.as_dict(),
            "rank_node_visits": rank_stats.node_visits,
            "select_node_visits": select_stats.node_visits,
            "mismatch_runs": len(runs), "runs_node_visits": run_stats.node_visits,
            "new_source_nodes": after["nodes"] - before["nodes"],
            "new_table_cells": after["table_cells"] - before["table_cells"],
            "build_ns": build_ns, "total_update_ns": update_ns,
            "prepare_median_ns": prepare_ns, "rank_median_ns": rank_ns,
            "select_median_ns": select_ns, "runs_median_ns": runs_ns}


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-dir", type=Path, default=Path("results"))
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)
    began = time.perf_counter()
    rows = []
    for exponent in range(8, 19):
        rows.append(benchmark_row(exponent, 0, distinct_contexts=True))
        for k in (1, 4, 16, 64):
            rows.append(benchmark_row(exponent, k))
    destination = args.output_dir / "operation_counts.csv"
    with destination.open("w", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    summary = {"row_count": len(rows), "python": sys.version,
               "platform": platform.platform(), "machine": platform.machine(),
               "timer": "time.perf_counter_ns", "query_repetitions": 31,
               "elapsed_seconds": time.perf_counter() - began,
               "timing_note": "Measured reference-Python times, not optimized-library comparisons.",
               "allocation_note": "Each row starts a fresh arena; nodes include all retained interned history.",
               "verification": "Every row checked against an independent dense Mealy-machine execution.",
               "one_quote_rows": [r for r in rows if r["source_hamming"] == 1],
               "same_source_different_context_rows": [r for r in rows if r["source_hamming"] == 0]}
    (args.output_dir / "benchmark_summary.json").write_text(
        json.dumps(summary, indent=2) + "\n")
    print(json.dumps({"rows": len(rows), "csv": str(destination),
                      "elapsed_seconds": summary["elapsed_seconds"],
                      "largest_one_quote": summary["one_quote_rows"][-1]}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
