"""Reproduce deterministic structural counts and the paper's figures.

Run from any directory: python3 experiments/run_experiments.py
The core experiments need only Python. Matplotlib is needed for figures.
"""
from __future__ import annotations

import argparse
import csv
from dataclasses import asdict
from fractions import Fraction as Q
import gc
import json
from pathlib import Path
import platform
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "src"), str(ROOT / "tests")]
from cdfmerge import Arena, Stats, cdf_merge, cdf_merge_with_objective
import dense_oracles as dense


def family(length: int):
    arena = Arena(range(3 * length))
    ancestor = arena.build([1] * (3 * length))
    versions = []
    for factors in ((5, 1, 4), (3, 4, 3), (2, 6, 2)):
        version = ancestor
        for block, factor in enumerate(factors):
            version = version.scale(block * length, (block + 1) * length, factor)
        versions.append(version)
    return arena, ancestor, versions


def separation_experiment(max_power: int):
    records = []
    for power in range(max_power + 1):
        length = 30 * 2**power
        arena, ancestor, versions = family(length)
        stats = Stats()
        result = cdf_merge_with_objective(versions, stats=stats)
        assert result.wasserstein_objective == Q(229 * length, 1800)
        merged = result.version.materialize()
        arrays = [v.materialize(normalize=True) for v in versions]
        differences = [sum(x != y for x, y in zip(merged, a)) for a in arrays]
        assert differences == [44 * length // 15, length // 6, 29 * length // 10]
        if arena.n <= 5760:
            assert tuple(merged) == dense.cdf_merge(arrays)
            assert result.wasserstein_objective == (
                dense.merge_objective(merged, arrays, [1] * (arena.n - 1) + [0]) / 3)
        record = {
            "n": arena.n, "block_length": length, "declared_edit_budget": 9,
            **asdict(stats), "changed_from_A": differences[0],
            "changed_from_B": differences[1], "changed_from_C": differences[2],
            "objective": str(result.wasserstein_objective),
            "dense_output_cells": arena.n,
        }
        records.append(record)
        print(json.dumps({"experiment": "separation", "n": arena.n,
                          "visits": stats.merge_visits,
                          "fresh_cores": stats.allocated_cores}), flush=True)
        del arena, ancestor, versions, result, merged, arrays
        gc.collect()
    return records


def edit_budget_experiment(n: int = 8192):
    records = []
    rng = random.Random(117803)
    arena = Arena(range(n))
    ancestor = arena.build([1 + (17 * i % 11) for i in range(n)])
    for k in (3, 6, 12, 24, 48, 96, 192, 384):
        versions = [ancestor] * 3
        for edit in range(k):
            which = edit % 3
            if edit % 4 == 0:
                versions[which] = versions[which].set(rng.randrange(n), rng.randrange(1, 16))
            else:
                lo, hi = sorted(rng.sample(range(n + 1), 2))
                factor = rng.choice((Q(1, 2), Q(3, 2), Q(2), Q(3)))
                versions[which] = versions[which].scale(lo, hi, factor)
        stats = Stats()
        result = cdf_merge_with_objective(versions, stats=stats)
        arrays = [v.materialize(normalize=True) for v in versions]
        assert tuple(result.version.materialize()) == dense.cdf_merge(arrays)
        assert result.wasserstein_objective == (
            dense.merge_objective(result.version.materialize(), arrays,
                                  [1] * (n - 1) + [0]) / 3)
        records.append({"n": n, "k": k, **asdict(stats)})
        print(json.dumps({"experiment": "edit_budget", "k": k,
                          "visits": stats.merge_visits}), flush=True)
    return records


def csv_write(name, records):
    with (ROOT / "results" / name).open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(records[0]))
        writer.writeheader()
        writer.writerows(records)


def figures(separation, budgets):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.size": 10, "axes.spines.top": False,
                         "axes.spines.right": False, "figure.dpi": 150,
                         "savefig.bbox": "tight", "font.family": "DejaVu Sans"})
    ink, teal, orange, purple = "#17394D", "#087E8B", "#C56832", "#7663A5"
    fig, axes = plt.subplots(1, 2, figsize=(10.8, 3.6))
    ns = [r["n"] for r in separation]
    axes[0].plot(ns, [r["merge_visits"] for r in separation], "o-",
                 color=teal, label="CDFMerge node visits")
    axes[0].plot(ns, [r["allocated_cores"] for r in separation], "s-",
                 color=ink, label="New immutable cores")
    axes[0].plot(ns, ns, "--", color=orange, label="Dense output cells (n)")
    axes[0].set(xscale="log", yscale="log", xlabel="Support size n",
                ylabel="Count", title="Fixed edit budget: at most 9")
    axes[0].legend(fontsize=8, frameon=False)
    axes[0].grid(alpha=.18)
    ks = [r["k"] for r in budgets]
    axes[1].plot(ks, [r["merge_visits"] for r in budgets], "o-", color=teal)
    axes[1].plot(ks, [r["allocated_cores"] for r in budgets], "s-", color=ink)
    axes[1].set(xscale="log", yscale="log", xlabel="Combined edit budget k",
                ylabel="Count", title="Mixed edits, n = 8,192")
    axes[1].grid(alpha=.18)
    fig.tight_layout()
    fig.savefig(ROOT / "figures" / "structural_counts.pdf")
    fig.savefig(ROOT / "figures" / "structural_counts.png")
    plt.close(fig)

    length = 60
    arena, _, versions = family(length)
    result = cdf_merge(versions)
    fig, axes = plt.subplots(1, 2, figsize=(10.8, 3.6))
    xs = [(i + 1) / length for i in range(arena.n)]
    for name, color, version in zip(("A", "B", "C"), (orange, purple, teal), versions):
        weights = version.materialize(normalize=True)
        cumulative = dense.cdf(weights)
        axes[0].plot([0] + xs, [0] + list(map(float, cumulative)),
                     color=color, linewidth=1.4, alpha=.8, label=name)
        axes[1].step(xs, [float(x * length) for x in weights], where="pre",
                     color=color, alpha=.65, linewidth=1.2)
    output = result.materialize()
    axes[0].plot([0] + xs, [0] + list(map(float, dense.cdf(output))),
                 color=ink, linewidth=2.8, linestyle="--", label="CDF median")
    axes[1].step(xs, [float(x * length) for x in output], where="pre",
                 color=ink, linewidth=2.3, linestyle="--", label="CDFMerge output")
    for ax in axes:
        ax.set_xlabel("Position / block length")
        ax.grid(alpha=.16)
        ax.axvline(1, color="gray", linewidth=.7, alpha=.5)
        ax.axvline(2, color="gray", linewidth=.7, alpha=.5)
    axes[0].set(ylabel="Cumulative mass", title="The selected input changes inside block 2")
    axes[0].legend(frameon=False, fontsize=8)
    axes[1].set(ylabel="Atom mass × block length", title="Ordinary reusable output weights")
    axes[1].legend(frameon=False, fontsize=8)
    fig.tight_layout()
    fig.savefig(ROOT / "figures" / "median_family.pdf")
    fig.savefig(ROOT / "figures" / "median_family.png")
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-power", type=int, default=10)
    parser.add_argument("--no-plots", action="store_true")
    args = parser.parse_args()
    (ROOT / "results").mkdir(exist_ok=True)
    (ROOT / "figures").mkdir(exist_ok=True)
    separation = separation_experiment(args.max_power)
    budgets = edit_budget_experiment()
    csv_write("separation.csv", separation)
    csv_write("edit_budget.csv", budgets)
    report = {"python": platform.python_version(), "platform": platform.platform(),
              "seed": 117803, "counts_are_wall_clock_timings": False,
              "fixed_family_objective": "229 * block_length / 1800",
              "separation": separation, "edit_budget": budgets}
    (ROOT / "results" / "experiments.json").write_text(json.dumps(report, indent=2) + "\n")
    if not args.no_plots:
        figures(separation, budgets)
    print("Experiments and exact checks passed.", flush=True)


if __name__ == "__main__":
    main()
