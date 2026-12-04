#!/usr/bin/env python3
"""Regenerate exact structural experiments; plotting uses matplotlib if present."""
from __future__ import annotations
import csv
from fractions import Fraction as F
import json
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from likelihooddag import Arena, LikelihoodIndex


def write_csv(path, records):
    with path.open("w", newline="") as output:
        writer = csv.DictWriter(output, fieldnames=list(records[0]))
        writer.writeheader()
        writer.writerows(records)


def occurrence_count(p, q):
    """Literal unshared proportional-frontier traversal, no memoization."""
    if not p.total or not q.total or p.core == q.core:
        return 1
    pl, pr = p.arena._children(p)
    ql, qr = q.arena._children(q)
    return 1 + occurrence_count(pl, ql) + occurrence_count(pr, qr)


def make_experiments():
    results = ROOT / "results"
    results.mkdir(exist_ok=True)
    repeated = []
    for height in [1, 2, 4, 8, 12, 16, 20, 24, 30, 36, 50, 60]:
        arena = Arena()
        p = arena.repeat(arena.build([1, 2]), height-1)
        q = arena.repeat(arena.build([2, 1]), height-1)
        index = LikelihoodIndex(p, q)
        assert index.stats["states"] == height+2
        assert index.stats["edges"] == 2*height
        assert index.stats["terminals"] == 2
        assert index.h(1) == F(1, 3)
        explicit = occurrence_count(p, q) if height <= 12 else None
        expected_occurrences = 2*p.length-1
        if explicit is not None:
            assert explicit == expected_occurrences
        rng = random.Random(20261203+height)
        max_sample_steps = 0
        for _ in range(50):
            coordinate = index.sample(1, rng)
            assert 0 <= coordinate < p.length and coordinate % 2 == 1
            steps = sum(index.last_sample.values())
            max_sample_steps = max(max_sample_steps, steps)
        repeated.append({
            "height": height, "logical_n": p.length,
            "arena_cores": len(arena.nodes), **index.stats,
            "contiguous_ratio_runs": p.length,
            "unfolded_calls_analytic": expected_occurrences,
            "unfolded_calls_measured": explicit if explicit is not None else "",
            "sample_max_structural_steps": max_sample_steps,
            "tv_exact": str(index.h(1)),
        })
    write_csv(results / "repeated_patterns.csv", repeated)

    arbitrary = []
    for height in [2, 4, 6, 8, 10, 12]:
        rng = random.Random(9173+height)
        arena = Arena()
        pvals = [rng.randrange(1, 100000) for _ in range(1 << height)]
        qvals = [rng.randrange(1, 100000) for _ in range(1 << height)]
        p, q = arena.build(pvals), arena.build(qvals)
        index = LikelihoodIndex(p, q)
        p_total, q_total = sum(pvals), sum(qvals)
        dense_tv = sum(abs(F(a, p_total)-F(b, q_total))
                       for a, b in zip(pvals, qvals))/2
        assert index.h(1) == dense_tv
        arbitrary.append({"height": height, "logical_n": p.length,
                          **index.stats,
                          "unfolded_calls_measured": occurrence_count(p, q)})
    write_csv(results / "unrelated_arrays.csv", arbitrary)

    independent = []
    for height in [1, 4, 8, 10, 12]:
        arena = Arena()
        vals = [1 + (i * 17 + i*i) % 31 for i in range(1 << height)]
        p = arena.build(vals)
        q = arena.build([37*x for x in vals])
        assert p.core == q.core
        index = LikelihoodIndex(p, q)
        assert index.stats["states"] == 1
        independent.append({"height": height, "logical_n": p.length,
                            "states": index.stats["states"],
                            "h_one_third": str(index.h(F(1, 3)))})
    write_csv(results / "independent_builds.csv", independent)

    arena = Arena()
    base = arena.uniform(20)
    current, rng = base, random.Random(7181)
    sparse = []
    for k in range(1, 65):
        position = rng.randrange(base.length)
        current = arena.assign(current, position, 2 + k % 7)
        if k in (1, 2, 4, 8, 16, 32, 64):
            index = LikelihoodIndex(base, current)
            calls = occurrence_count(base, current)
            assert index.stats["states"] <= calls
            sparse.append({"point_edits": k, "logical_n": base.length,
                           **index.stats, "unfolded_calls_measured": calls})
    write_csv(results / "sparse_edits.csv", sparse)

    arena = Arena()
    p = arena.repeat(arena.build([1, 2]), 29)
    q = arena.repeat(arena.build([2, 1]), 29)
    index = LikelihoodIndex(p, q)
    curve = []
    for i in range(61):
        t = F(i, 20)
        expected = (1-t if t <= F(1, 2) else
                    (2-t)/3 if t <= 2 else F(0))
        actual = index.h(t)
        assert actual == expected
        curve.append({"threshold": str(t), "mass": str(actual)})
    write_csv(results / "threshold_curve.csv", curve)

    summary = {
        "status": "all exact experiment assertions passed",
        "repeated_families": len(repeated),
        "unrelated_families": len(arbitrary),
        "independent_builds": len(independent),
        "sparse_edit_checkpoints": len(sparse),
        "exact_curve_points": len(curve),
        "largest_universe": repeated[-1],
        "billion_coordinate_example": next(r for r in repeated if r["height"] == 30),
        "unrelated_largest": arbitrary[-1],
        "notes": [
            "Counts are structural, not wall-clock speedups.",
            "Repeated large arrays use compressed constructors.",
            "Analytic occurrence counts are not timed executions.",
            "max_fraction_bits excludes source cores, temporaries and query parameters."
        ],
    }
    (results / "experiment_summary.json").write_text(json.dumps(summary, indent=2)+"\n")
    table = [
        r"\paragraph{Recorded structural experiments.}",
        r"All experiment assertions passed. Table~\ref{tab:measured} records",
        r"measured graph sizes. The occurrence count $2n-1$ is analytic for",
        r"large universes and was independently enumerated through $n=4096$.",
        r"On the unrelated $n=4096$ fixture, the graph has "
        + str(arbitrary[-1]["states"]) + r" states, displaying the linear worst case.",
        r"\begin{table}[ht]\centering\small",
        r"\caption{Exact counts for alternating repeated inputs.}\label{tab:measured}",
        r"\begin{tabular}{rrrrr}\toprule",
        r"$H$ & Logical $n$ & States $S$ & Edges & Terminals\\\midrule",
    ]
    for row in repeated:
        if row["height"] in (4, 12, 20, 30, 36, 60):
            table.append(f'{row["height"]} & {row["logical_n"]:,} & '
                         f'{row["states"]} & {row["edges"]} & '
                         f'{row["terminals"]}'+r"\\")
    table += [r"\bottomrule\end{tabular}\end{table}"]
    (results / "experiment_summary.tex").write_text("\n".join(table)+"\n")
    make_plots(repeated, arbitrary, curve)
    print(json.dumps(summary, indent=2))


def make_plots(repeated, arbitrary, curve):
    try:
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
    except ImportError:
        print("matplotlib is unavailable; exact CSV/JSON/TeX results are complete.")
        return
    out = ROOT / "paper" / "figures"
    out.mkdir(exist_ok=True)
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                         "axes.spines.top": False, "axes.spines.right": False,
                         "pdf.fonttype": 42, "ps.fonttype": 42})
    fig, ax = plt.subplots(figsize=(7.0, 3.5))
    ax.plot([r["height"] for r in repeated],
            [r["unfolded_calls_analytic"] for r in repeated],
            "--", color="#BC5A30", label="Unshared traversal: 2n − 1 (analytic)")
    ax.plot([r["height"] for r in repeated],
            [r["states"] for r in repeated],
            "o-", color="#087E8B", label="LikelihoodDAG states: H + 2 (measured)")
    ax.set_yscale("log")
    ax.set_xlabel("Coordinate bits H  (logical universe n = 2ᴴ)")
    ax.set_ylabel("Comparison records / calls")
    ax.set_xlim(0, 61)
    ax.grid(True, which="major", alpha=.16)
    ax.legend(loc="upper left", frameon=False, fontsize=9)
    fig.tight_layout()
    fig.savefig(out / "state_counts.pdf")
    fig.savefig(out / "state_counts.png", dpi=180)
    plt.close(fig)

    fig, ax = plt.subplots(figsize=(6.3, 3.0))
    ts = [float(F(r["threshold"])) for r in curve]
    ys = [float(F(r["mass"])) for r in curve]
    ax.plot(ts, ys, color="#087E8B", linewidth=2)
    ax.fill_between(ts, ys, color="#087E8B", alpha=.12)
    ax.scatter([1], [1/3], color="#BC5A30", zorder=4)
    ax.annotate("TV = H₁ = 1/3", (1, 1/3), (1.35, .65),
                arrowprops={"arrowstyle": "-", "color": "#17394D"},
                color="#17394D")
    for x in (.5, 2):
        ax.axvline(x, color="#17394D", alpha=.25, linestyle=":")
    ax.set_xlabel("Query-time threshold t")
    ax.set_ylabel("Excess mass Hₜ(P, Q)")
    ax.set_xlim(0, 3)
    ax.set_ylim(-.025, 1.04)
    ax.grid(True, alpha=.14)
    fig.tight_layout()
    fig.savefig(out / "threshold_curve.pdf")
    fig.savefig(out / "threshold_curve.png", dpi=180)
    plt.close(fig)


if __name__ == "__main__":
    make_experiments()

