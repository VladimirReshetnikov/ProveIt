"""Reproduce RefreshTree structural scaling measurements and export figures.

Default experiment: n=1024, pool sizes 2**10 through 2**18, 64 independent
refreshes of one fresh iid source pool per size, with TV=1/M. A separate
fixed-pool drift sweep uses M=65536. Trials reuse their source pool and hence
their rejection counts are conditionally Binomial(m_deficient,rho); the
source-specific conditional expectation is recorded explicitly.

The scan comparator records M necessary slot inspections, not invented time.
Initialization, validation, and figure generation are outside refresh timing.
Python timing is descriptive and machine-dependent. No external dependencies
are needed for measurements; figure export additionally needs Matplotlib.
"""

from __future__ import annotations

import argparse
import csv
from dataclasses import asdict
from fractions import Fraction
import gc
import hashlib
import json
from pathlib import Path
import platform
from random import Random
import statistics
import sys
import time

from ratio_bridge import RatioBridge, WeightTree
from refreshtree import RefreshTree, Stats
from series_random import bounded_geometric


ROOT = Path(__file__).resolve().parents[1]
SEED = 2026120301


def _fraction(value: Fraction) -> str:
    return f"{value.numerator}/{value.denominator}"


def _source(size: int, universe: int, seed: int):
    rng = Random(seed)
    start = time.perf_counter()
    distribution = WeightTree([1] * universe).initial
    values = [rng.randrange(universe) for _ in range(size)]
    deficient_count = sum(x >= universe // 2 for x in values)
    # All coordinates are certified positive because the source is uniform.
    pool = RefreshTree.from_values(distribution, values, validate=False)
    preparation_seconds = time.perf_counter() - start
    return pool, deficient_count, preparation_seconds


def _case(pool, deficient_count, preparation_seconds, delta, trials, family,
          source_seed, case_number):
    size, universe = pool.size, pool.distribution.n
    scale = (1 + 2 * delta) / (1 - 2 * delta)
    target = pool.distribution.scale(0, universe // 2, scale)
    bridge = RatioBridge(pool.distribution, target)
    assert bridge.tv == delta
    rho = 2 * delta
    conditional_expected = deficient_count * rho
    rows = []
    before_slots, before_occurrences = pool._slots, pool._occurrences
    for trial in range(trials):
        trial_seed = SEED + 1000003 * case_number + 1009 * trial
        rng, counters = Random(trial_seed), Stats()
        start = time.perf_counter()
        result, changes = pool.refresh(target, rng, stats=counters,
                                       gap_sampler=bounded_geometric)
        elapsed = time.perf_counter() - start
        # Verify only actual output edits, outside the timed region. No full
        # pool scan is hidden inside the measured refresh.
        assert pool._slots is before_slots and pool._occurrences is before_occurrences
        assert len(changes) == counters.rejected_slots
        seen = set()
        for slot, old, new in changes:
            assert slot not in seen
            seen.add(slot)
            assert pool.get(slot) == old
            assert result.get(slot) == new
            assert old >= universe // 2 and new < universe // 2
        if not changes:
            assert result._slots is pool._slots
            assert result._occurrences is pool._occurrences
        data = vars(counters).copy()  # includes duck-typed series-specific fields
        tree_visits = sum(data.get(name, 0) for name in (
            "compare_visits", "avl_visits", "slot_visits", "sample_steps", "run_search_steps"))
        row = {
            "family": family, "n": universe, "M": size, "trial": trial,
            "source_seed": source_seed, "trial_seed": trial_seed,
            "delta": _fraction(delta), "scale": _fraction(scale),
            "rho_deficient": _fraction(rho), "source_deficient_count": deficient_count,
            "conditional_expected_K": _fraction(conditional_expected),
            "conditional_expected_K_float": float(conditional_expected),
            "unconditional_expected_K": float(size * delta),
            "K": len(changes), "tree_visits": tree_visits,
            "pool_node_allocations": counters.avl_allocations + counters.slot_allocations,
            "scan_slot_inspections": size,
            "source_preparation_seconds": preparation_seconds,
            "refresh_seconds": elapsed,
        }
        row.update(data)
        rows.append(row)
        del result, changes
    summary = {
        "family": family, "n": universe, "M": size, "delta": _fraction(delta),
        "scale": _fraction(scale), "trials": trials,
        "source_seed": source_seed, "source_deficient_count": deficient_count,
        "conditional_expected_K": _fraction(conditional_expected),
        "conditional_expected_K_float": float(conditional_expected),
        "unconditional_expected_K": float(size * delta),
        "mean_K": statistics.mean(row["K"] for row in rows),
        "total_K": sum(row["K"] for row in rows),
        "mean_tree_visits": statistics.mean(row["tree_visits"] for row in rows),
        "mean_pool_node_allocations": statistics.mean(row["pool_node_allocations"] for row in rows),
        "mean_gap_calls": statistics.mean(row["gap_calls"] for row in rows),
        "mean_series_terms": statistics.mean(row.get("series_terms", 0) for row in rows),
        "mean_random_bits_geometric_only": statistics.mean(row["random_bits"] for row in rows),
        "mean_refresh_seconds": statistics.mean(row["refresh_seconds"] for row in rows),
        "median_refresh_seconds": statistics.median(row["refresh_seconds"] for row in rows),
        "min_refresh_seconds": min(row["refresh_seconds"] for row in rows),
        "max_refresh_seconds": max(row["refresh_seconds"] for row in rows),
        "source_preparation_seconds": preparation_seconds,
        "scan_slot_inspections": size,
        "maximum_series_terms_in_one_coin": max(row.get("max_series_terms", 0) for row in rows),
        "maximum_recorded_series_operand_bits": max(row.get("max_operand_bits", 0) for row in rows),
    }
    print(json.dumps({"case_complete": family, "M": size, "delta": _fraction(delta),
                      "trials": trials, "mean_K": summary["mean_K"],
                      "mean_tree_visits": summary["mean_tree_visits"]}), flush=True)
    return rows, summary


def _write_csv(path, rows):
    fields = list(rows[0])
    for row in rows:
        for key in row:
            if key not in fields:
                fields.append(key)
    with path.open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields)
        writer.writeheader()
        writer.writerows(rows)


def write_table(summaries):
    path = ROOT / "paper" / "benchmark_table.tex"
    lines = [
        r"\begin{table}[ht]", r"\centering\small",
        r"\caption{Measured structural work at $n=1024$ and $\delta=1/M$. Each row uses 64 independent refreshes of one fixed, initially iid source pool. Expected $K$ is conditional on that source. The last column is the required number of slot inspections for a full scan, not a timing measurement.}",
        r"\label{tab:structural-scaling}",
        r"\begin{tabular}{rrrrrr}", r"\toprule",
        r"$M$ & Expected $K$ & Mean $K$ & Mean tree visits & Mean new nodes & Scan slots\\",
        r"\midrule",
    ]
    for row in summaries:
        if row["family"] != "size":
            continue
        lines.append(f"{row['M']:,} & {row['conditional_expected_K_float']:.3f} & "
                     f"{row['mean_K']:.3f} & {row['mean_tree_visits']:.1f} & "
                     f"{row['mean_pool_node_allocations']:.1f} & {row['M']:,} " + r"\\")
    lines += [r"\bottomrule", r"\end{tabular}", r"\end{table}", ""]
    path.write_text("\n".join(lines))


def make_figure(summaries):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.ticker import ScalarFormatter

    plt.rcParams.update({"font.size": 10, "axes.spines.top": False,
                         "axes.spines.right": False, "savefig.dpi": 180,
                         "font.family": "DejaVu Sans"})
    size = [row for row in summaries if row["family"] == "size"]
    drift = [row for row in summaries if row["family"] == "drift"]
    fig, axes = plt.subplots(1, 2, figsize=(11.5, 4.4))
    left, right = axes
    left.loglog([r["M"] for r in size], [r["mean_tree_visits"] for r in size],
                "o-", color="#125b78", linewidth=2, label="RefreshTree: mean tree visits")
    left.loglog([r["M"] for r in size], [r["M"] for r in size],
                "--", color="#9b5d23", linewidth=1.8, label="Full scan: required slot inspections")
    left.set_xlabel("Number of identified samples M")
    left.set_ylabel("Operation count")
    left.set_title("Small changes: TV = 1/M, n = 1024", loc="left", fontsize=11)
    left.grid(True, which="major", color="#dddddd", linewidth=.7)
    left.legend(frameon=False, fontsize=8, loc="upper left")

    x = [1 + r["mean_K"] for r in drift]
    right.loglog(x, [1 + r["mean_tree_visits"] for r in drift],
                 "o-", color="#125b78", linewidth=2, label="1 + mean tree visits")
    right.loglog(x, [1 + r["mean_pool_node_allocations"] for r in drift],
                 "s-", color="#32956c", linewidth=1.8, label="1 + mean allocated pool nodes")
    right.set_xlabel("1 + mean actual replacements K")
    right.set_ylabel("1 + operation / allocation count")
    right.set_title("Work follows replacements: M = 65536", loc="left", fontsize=11)
    right.grid(True, which="major", color="#dddddd", linewidth=.7)
    right.legend(frameon=False, fontsize=8, loc="upper left")
    fig.text(.07, .015,
             "Counts exclude initialization. Trials reuse their source pool. Allocations include temporary path copies.\n"
             "Geometric-sampler counters are recorded separately. These plots do not compare wall-clock speed.",
             fontsize=8, color="#555555")
    fig.tight_layout(rect=(0, .10, 1, 1))
    fig.savefig(ROOT / "figures" / "scaling.pdf", bbox_inches="tight")
    fig.savefig(ROOT / "figures" / "scaling.png", bbox_inches="tight")
    plt.close(fig)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true", help="smaller exploratory run")
    parser.add_argument("--figures-only", action="store_true")
    parser.add_argument("--skip-figures", action="store_true")
    args = parser.parse_args(argv)
    for folder in ("artifacts", "figures", "paper"):
        (ROOT / folder).mkdir(parents=True, exist_ok=True)
    destination = ROOT / "artifacts" / "benchmark.json"
    if args.figures_only:
        payload = json.loads(destination.read_text())
        make_figure(payload["summaries"])
        write_table(payload["summaries"])
        return
    rows, summaries = [], []
    universe = 1024
    case_number = 0
    powers = range(10, 15 if args.quick else 19)
    for exponent in powers:
        count = 1 << exponent
        source_seed = SEED + exponent
        pool, deficient, preparation = _source(count, universe, source_seed)
        data, summary = _case(pool, deficient, preparation, Fraction(1, count),
                              8 if args.quick else 64, "size", source_seed, case_number)
        rows.extend(data)
        summaries.append(summary)
        case_number += 1
        del pool
        gc.collect()
    count = 65536
    source_seed = SEED + 989
    pool, deficient, preparation = _source(count, universe, source_seed)
    for delta in [Fraction(0), Fraction(1, count), Fraction(16, count),
                  Fraction(256, count), Fraction(1, 4)]:
        repetitions = (1 if args.quick else 4) if delta == Fraction(1, 4) else (4 if args.quick else 32)
        data, summary = _case(pool, deficient, preparation, delta, repetitions,
                              "drift", source_seed, case_number)
        rows.extend(data)
        summaries.append(summary)
        case_number += 1
    files = ["benchmark.py", "refreshtree.py", "ratio_bridge.py", "series_random.py"]
    payload = {
        "experiment": "RefreshTree exact structural scaling",
        "mode": "quick" if args.quick else "full",
        "seed": SEED,
        "machine": {"python": sys.version, "platform": platform.platform(),
                    "processor": platform.processor()},
        "source_sha256": {name: hashlib.sha256((ROOT / "code" / name).read_bytes()).hexdigest()
                          for name in files},
        "method": {
            "source": "One fresh uniform iid source pool per size; fixed source reused within case",
            "trials": "Independent fresh pseudorandom seeds conditional on that fixed source",
            "rejections": "Conditionally Bin(source_deficient_count, 2*delta); unconditional mean M*delta",
            "tree_visits": "compare_visits + avl_visits + slot_visits + sample_steps + run_search_steps",
            "allocations": "All newly allocated AVL and slot nodes, including overwritten intermediate paths",
            "scan": "Conceptual matching labelled scan comparator requires M slot inspections; no timing invented",
            "timing": "time.perf_counter around refresh only; source initialization/output validation excluded",
            "random_bits": "Counter covers geometric sampler only; residual sampler random bits are not instrumented",
            "scope": "Structural workload demonstration; no production implementation speed claim",
        },
        "summaries": summaries,
        "trials": rows,
    }
    destination.write_text(json.dumps(payload, indent=2) + "\n")
    _write_csv(ROOT / "artifacts" / "benchmark.csv", rows)
    _write_csv(ROOT / "artifacts" / "benchmark_summary.csv", summaries)
    write_table(summaries)
    if not args.skip_figures:
        make_figure(summaries)
    print(json.dumps({"benchmark_complete": str(destination), "cases": len(summaries),
                      "trials": len(rows)}), flush=True)


if __name__ == "__main__":
    main()
