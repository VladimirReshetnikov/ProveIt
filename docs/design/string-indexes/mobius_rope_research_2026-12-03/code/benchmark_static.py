"""Reproduce the successful-match demonstration for the frozen index.

This measures the implemented static projective LCE algorithm, including
its one-time build cost.  It does not measure the theoretical GKK dynamic
string backend.  The comparator is the independent exact linear scan in
projective.naive_lcp.  Results are environment-specific Python timings,
not evidence of publication priority or asymptotic optimality.

Default outputs: results/static_benchmark.json and .csv, relative to the
archive root.  Run ``python code/benchmark_static.py`` to regenerate them.
"""

from __future__ import annotations

import argparse
import csv
import json
from pathlib import Path
import platform
import random
import statistics
import sys
import time

from projective import PrimeField, naive_lcp, transform
from static_index import StaticProjectiveLCE


def one_size(n: int, trials: int, queries: int, seed: int) -> dict:
    field = PrimeField(1009)
    rng = random.Random(seed + n)
    source = tuple(None if i % 19 == 0 else rng.randrange(field.p) for i in range(n))
    image = transform(source, (3, 7, 5, 11), field)
    prefix_a, prefix_b = (0, 1, 2, 3, 4), (19, 23, 29, 31, 37, 41, 43)
    track_a, track_b = prefix_a + source, prefix_b + image
    before = time.perf_counter()
    index = StaticProjectiveLCE((track_a, track_b), field)
    build_seconds = time.perf_counter() - before

    requests = []
    for j in range(queries):
        start = (j * 37) % max(1, n // 4)
        length = n - start
        # Explicit scan operands are prepared before timing.  The static
        # index receives only track IDs, offsets and the same length cap.
        requests.append((start, length, source[start:], image[start:]))

    for start, length, left, right in requests:
        assert index.lce(0, len(prefix_a) + start, 1, len(prefix_b) + start, length) == length
        assert naive_lcp(left, right, field) == length
    raw_max = index.max_raw_calls

    scan_samples = []
    fast_samples = []
    fast_repetitions = 8
    for _ in range(trials):
        before = time.perf_counter()
        total = 0
        for start, length, left, right in requests:
            total += naive_lcp(left, right, field)
        scan_samples.append((time.perf_counter() - before) / queries)
        assert total == sum(row[1] for row in requests)

        before = time.perf_counter()
        total = 0
        for _ in range(fast_repetitions):
            for start, length, left, right in requests:
                total += index.lce(0, len(prefix_a) + start, 1, len(prefix_b) + start, length)
        fast_samples.append((time.perf_counter() - before) / (queries * fast_repetitions))
        assert total == fast_repetitions * sum(row[1] for row in requests)

    fast = statistics.median(fast_samples)
    scan = statistics.median(scan_samples)
    assert raw_max <= 3 and index.max_raw_calls <= 3
    return {
        "n": n,
        "points_indexed": len(track_a) + len(track_b),
        "minimum_match_length": min(row[1] for row in requests),
        "maximum_match_length": n,
        "preprocessing_seconds": build_seconds,
        "rmq_array_cells": index.rmq.storage_words(),
        "queries_per_trial": queries,
        "trials": trials,
        "raw_lce_calls_max": index.max_raw_calls,
        "indexed_microseconds": fast * 1e6,
        "scan_microseconds": scan * 1e6,
        "observed_scan_over_index": scan / fast,
        "indexed_trial_microseconds": [x * 1e6 for x in fast_samples],
        "scan_trial_microseconds": [x * 1e6 for x in scan_samples],
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-dir", type=Path, default=Path(__file__).resolve().parents[1] / "results")
    parser.add_argument("--sizes", type=int, nargs="+", default=[256, 1024, 4096, 16384])
    parser.add_argument("--trials", type=int, default=3)
    parser.add_argument("--queries", type=int, default=32)
    parser.add_argument("--seed", type=int, default=20261203)
    args = parser.parse_args()
    if min(args.sizes) < 4 or args.trials < 1 or args.queries < 1:
        parser.error("sizes >= 4, trials >= 1 and queries >= 1 are required")
    rows = []
    for n in args.sizes:
        result = one_size(n, args.trials, args.queries, args.seed)
        rows.append(result)
        print(f"n={n}: build {result['preprocessing_seconds']:.4f}s; index {result['indexed_microseconds']:.3f}us; scan {result['scan_microseconds']:.3f}us; raw calls <= {result['raw_lce_calls_max']}", flush=True)
    payload = {
        "status": "passed",
        "description": "Frozen exact projective LCE on successful finite-field window matches; direct exact projective-prefix scan comparator.",
        "scope": "Environment-specific Python demonstration. Includes build cost. Does not benchmark the theoretical dynamic-string backend.",
        "field_prime": 1009,
        "seed": args.seed,
        "python": sys.version,
        "platform": platform.platform(),
        "machine": platform.machine(),
        "rows": rows,
    }
    args.output_dir.mkdir(parents=True, exist_ok=True)
    (args.output_dir / "static_benchmark.json").write_text(json.dumps(payload, indent=2) + "\n")
    columns = [
        "n", "points_indexed", "minimum_match_length", "maximum_match_length",
        "preprocessing_seconds", "rmq_array_cells", "queries_per_trial", "trials",
        "raw_lce_calls_max", "indexed_microseconds", "scan_microseconds", "observed_scan_over_index",
    ]
    with (args.output_dir / "static_benchmark.csv").open("w", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=columns)
        writer.writeheader()
        writer.writerows({name: row[name] for name in columns} for row in rows)


if __name__ == "__main__":
    main()
