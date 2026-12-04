#!/usr/bin/env python3
"""Reproducible structural-operation experiments, with no speed claims.

The main experiment uses equal-size supports and therefore no fresh random
choices during refresh. Its initial samples are independent uniform subsets.
The non-dyadic changed interval has length sqrt(U)+3. Initial sampling,
support construction, pair compilation, and refresh are counted separately.
"""
from __future__ import annotations

import argparse
import csv
import json
import math
import random
import statistics
import sys
import time
from dataclasses import asdict
from pathlib import Path

from rank_transport import Arena, Stats, refresh, sample_uniform


RESULTS = Path(__file__).resolve().parents[1] / "results"
SEED_BASE = 2026120304000000


class ForbiddenRandom:
    def randrange(self, stop):
        raise AssertionError("Equal-size refresh unexpectedly requested randomness")


def stats_dict(stats):
    result = asdict(stats)
    result["structural_visits"] = stats.structural_visits
    return result


def write_csv(path, rows):
    if not rows:
        return
    with path.open("w", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def support_pair(height):
    arena = Arena(height)
    u = arena.universe_size
    n = u // 2
    d = math.isqrt(u) + 3
    initial_stats, edit_stats, bridge_stats = Stats(), Stats(), Stats()
    source = arena.assign(arena.empty, 0, n, stats=initial_stats)
    target = arena.assign(source, 0, d, False, stats=edit_stats)
    target = arena.assign(target, n, n + d, True, stats=edit_stats)
    difference = arena.compile_difference(source, target, bridge_stats)
    assert arena.count(source) == arena.count(target) == n
    assert difference.removed_count == difference.added_count == d
    return arena, source, target, difference, d, initial_stats, edit_stats, bridge_stats


def run_scaling(heights, trials):
    raw_rows, summary_rows = [], []
    for height in heights:
        group = []
        for trial in range(trials):
            (arena, source, target, difference, d,
             source_stats, edit_stats, bridge_stats) = support_pair(height)
            u, k = arena.universe_size, math.isqrt(arena.universe_size)
            seed = SEED_BASE + height * 10000 + trial
            sample_stats = Stats()
            sample = sample_uniform(arena, source, k, random.Random(seed), stats=sample_stats)
            result = refresh(arena, source, target, sample, ForbiddenRandom(), difference=difference)
            assert arena.count(sample) == arena.count(result.root) == k
            assert result.stats.pair_visits == 0
            assert result.stats.rng_draws == 0
            assert result.stats.hg_draws == 0
            assert len(result.removed) == len(result.added)
            assert all(0 <= x < d for x in result.removed)
            assert all(u // 2 <= x < u // 2 + d for x in result.added)
            row = {
                "height": height, "universe_size": u, "population_size": u // 2,
                "sample_size": k, "deleted_support_items": d, "added_support_items": d,
                "trial": trial, "seed": seed,
                "initial_support_visits": source_stats.structural_visits,
                "two_range_edit_visits": edit_stats.structural_visits,
                "initial_sample_visits": sample_stats.structural_visits,
                "initial_sample_rng_draws": sample_stats.rng_draws,
                "bridge_visits": bridge_stats.structural_visits,
                "bridge_pair_visits": bridge_stats.pair_visits,
                "refresh_visits": result.stats.structural_visits,
                "intersection_visits": result.stats.intersection_visits,
                "rank_visits": result.stats.rank_visits,
                "select_visits": result.stats.select_visits,
                "assign_visits": result.stats.assign_visits,
                "complement_visits": result.stats.complement_visits,
                "enumerate_visits": result.stats.enumerate_visits,
                "refresh_dict_probes": result.stats.dict_probes,
                "refresh_allocations": result.stats.allocations,
                "refresh_rng_draws": result.stats.rng_draws,
                "actual_replacements": len(result.removed),
                "expected_replacements": k * d / (u // 2),
                "literal_sample_scan_items": k,
                "recordwise_support_edits": 2 * d,
            }
            group.append(row)
            raw_rows.append(row)
        first = group[0]
        summary_rows.append({
            "height": height, "universe_size": first["universe_size"],
            "population_size": first["population_size"], "sample_size": first["sample_size"],
            "changed_items_per_side": first["deleted_support_items"], "trials": trials,
            "expected_replacements": first["expected_replacements"],
            "mean_actual_replacements": statistics.mean(row["actual_replacements"] for row in group),
            "max_actual_replacements": max(row["actual_replacements"] for row in group),
            "bridge_visits": first["bridge_visits"],
            "mean_refresh_visits": statistics.mean(row["refresh_visits"] for row in group),
            "max_refresh_visits": max(row["refresh_visits"] for row in group),
            "mean_bridge_plus_refresh_visits": statistics.mean(row["bridge_visits"] + row["refresh_visits"] for row in group),
            "mean_initial_sample_visits": statistics.mean(row["initial_sample_visits"] for row in group),
            "literal_sample_scan_items": first["literal_sample_scan_items"],
            "recordwise_support_edits": first["recordwise_support_edits"],
            "refresh_rng_draws": max(row["refresh_rng_draws"] for row in group),
        })
        print(json.dumps(summary_rows[-1]), flush=True)
    return raw_rows, summary_rows


def run_compressed_no_hit():
    rows = []
    for height in (16, 24, 32, 40):
        (arena, source, target, difference, d,
         source_stats, edit_stats, bridge_stats) = support_pair(height)
        u = arena.universe_size
        k = u // 4
        sample_stats = Stats()
        sample = arena.assign(arena.empty, d + 1, d + 1 + k, stats=sample_stats)
        result = refresh(arena, source, target, sample, ForbiddenRandom(), difference=difference)
        assert result.root == sample
        assert not result.removed and not result.added
        assert result.stats.enumerate_visits == 0
        rows.append({
            "height": height, "universe_size": u, "population_size": u // 2,
            "sample_size": k, "changed_items_per_side": d,
            "initial_support_visits": source_stats.structural_visits,
            "two_range_edit_visits": edit_stats.structural_visits,
            "compressed_sample_build_visits": sample_stats.structural_visits,
            "bridge_visits": bridge_stats.structural_visits,
            "refresh_visits": result.stats.structural_visits,
            "refresh_enumerate_visits": result.stats.enumerate_visits,
            "actual_replacements": result.replacements,
            "literal_sample_scan_items": k, "recordwise_support_edits": 2 * d,
            "same_root": result.root == sample,
        })
    return rows


def run_growth_accounting():
    """Expose rather than hide the exact reference hypergeometric costs."""
    rows = []
    for height, k in ((8, 8), (10, 16), (12, 32)):
        arena = Arena(height)
        u = arena.universe_size
        source = arena.assign(arena.empty, 0, u // 4)
        target = arena.assign(source, u // 2, 3 * u // 4 + 3)
        bridge_stats = Stats()
        difference = arena.compile_difference(source, target, bridge_stats)
        for trial in range(8):
            seed = SEED_BASE + 900000 + height * 100 + trial
            sample = sample_uniform(arena, source, k, random.Random(seed))
            result = refresh(arena, source, target, sample, random.Random(seed + 37), difference=difference)
            stats = result.stats
            assert arena.count(result.root) == k
            rows.append({
                "height": height, "universe_size": u, "sample_size": k,
                "source_population": arena.count(source), "target_population": arena.count(target),
                "trial": trial, "seed": seed, "bridge_visits": bridge_stats.structural_visits,
                "refresh_structural_visits": stats.structural_visits,
                "actual_replacements": result.replacements,
                "rng_draws_total": stats.rng_draws,
                "rng_requested_bits_total": stats.rng_requested_bits,
                "hypergeom_terms": stats.hg_terms,
                "hypergeom_integer_ops": stats.hg_integer_ops,
                "hypergeom_binomial_calls": stats.hg_binomial_calls,
                "hypergeom_peak_integer_bits": stats.hg_peak_integer_bits,
                "hypergeom_rng_draws": stats.hg_draws,
                "hypergeom_requested_bits": stats.hg_requested_bits,
            })
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=40)
    parser.add_argument("--min-height", type=int, default=8)
    parser.add_argument("--max-height", type=int, default=20)
    args = parser.parse_args()
    if args.trials < 1 or args.min_height < 6 or args.max_height < args.min_height:
        parser.error("Require trials>=1 and 6<=min-height<=max-height")
    heights = list(range(args.min_height, args.max_height + 1, 2))
    RESULTS.mkdir(parents=True, exist_ok=True)
    started = time.perf_counter()
    raw, summary = run_scaling(heights, args.trials)
    no_hit = run_compressed_no_hit()
    growth = run_growth_accounting()
    write_csv(RESULTS / "scaling_trials.csv", raw)
    write_csv(RESULTS / "scaling_summary.csv", summary)
    write_csv(RESULTS / "compressed_no_hit.csv", no_hit)
    write_csv(RESULTS / "growth_cost_accounting.csv", growth)
    report = {
        "program": "experiments.py", "python": sys.version.split()[0],
        "trials_per_size": args.trials, "heights": heights,
        "seed_base": SEED_BASE, "generation_elapsed_seconds": time.perf_counter() - started,
        "main_scenario": {
            "A": "[0,U/2)", "B": "[d,U/2+d)",
            "d": "floor(sqrt(U))+3 (non-dyadic endpoint)", "k": "floor(sqrt(U))",
            "support_edit_count": 2, "expected_replacements": "k*d/(U/2)",
            "independent_initial_samples": True, "fresh_arena_per_trial": True,
        },
        "counter_model": {
            "structural_visits": "Sum of pair, intersection, rank, select, assign, complement and enumerate node visits",
            "initial_sample": "Measured and reported separately; excluded from refresh totals",
            "bridge": "Compiled separately and passed to refresh; refresh pair_visits=0",
            "dictionary": "Exact tuple dictionary; probes and allocations counted separately from structural visits",
            "randomness": "Uniform integer calls; requested range widths do not count implementation rejection bits",
            "growth_backend": "Exact integer binomial-CDF; terms, binomial calls, arithmetic operations and integer widths reported separately",
        },
        "baselines": {
            "literal_sample_scan_items": "k inspected members for an explicit scan of the old sample",
            "recordwise_support_edits": "2d atomic support membership edits when replaying every changed item",
            "scope": "Named operational baselines, not lower bounds on all indexed samplers and not comparable CPU instruction counts",
        },
        "limitations": [
            "No wall-clock performance advantage is claimed.",
            "The zero-hit interval sample is a deterministic complexity witness, not a random-sampling experiment.",
            "Forty-sample means illustrate operation counts; correctness and exact laws are established in the separate exhaustive verification suite.",
            "The growth backend is exact but its arbitrary-precision binomial arithmetic is intentionally not hidden in an O(1) random-variate assumption.",
        ],
        "scaling_summary": summary,
        "compressed_no_hit": no_hit,
        "output_files": ["scaling_trials.csv", "scaling_summary.csv", "compressed_no_hit.csv", "growth_cost_accounting.csv"],
    }
    (RESULTS / "experiments.json").write_text(json.dumps(report, indent=2) + "\n")
    print("Wrote experiment tables to", RESULTS)


if __name__ == "__main__":
    main()
