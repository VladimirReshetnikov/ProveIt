"""Rebuild publication figures and LaTeX tables from exact inputs/receipts.

Requires Matplotlib. Run from any working directory.
"""
from __future__ import annotations

import csv
import json
import sys
from fractions import Fraction as F
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import ScalarFormatter

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from cdfbridge import Arena, compare, eager_compare

FIG = ROOT / "paper" / "figures"
RESULTS = ROOT / "results"
FIG.mkdir(parents=True, exist_ok=True)
RESULTS.mkdir(parents=True, exist_ok=True)

INK = "#15354B"
TEAL = "#087F8C"
RUST = "#B55332"
GREY = "#6E7D87"
plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 9,
    "axes.labelcolor": INK, "text.color": INK,
    "axes.edgecolor": "#B6C3CB", "axes.spines.top": False,
    "axes.spines.right": False, "axes.titleweight": "semibold",
    "grid.color": "#DDE5EA", "grid.linewidth": .6,
    "savefig.facecolor": "white", "pdf.fonttype": 42,
})


def worked_example():
    x = [0, 1, 3, 4, 7, 8, 10, 14]
    w = [1, 2, 3, 4, 3, 2, 4, 1]
    arena = Arena(x)
    original = arena.build(w)
    changed = original.scale(2, 6, 2)
    result = compare(original, changed)
    oracle = eager_compare(x, w, changed.weights())
    assert all(getattr(result, key) == value for key, value in oracle.items())
    assert result.wasserstein1 == F(23, 40)
    assert result.kolmogorov_smirnov == F(3, 32)
    assert result.signed_cdf_area == F(-11, 40)
    assert result.maximum_integrated_cdf_difference == F(3, 20)
    assert result.maximum_stop_loss_difference == F(17, 40)
    p = [F(v, sum(w)) for v in w]
    qw = changed.weights()
    q = [v / sum(qw) for v in qw]
    c, current = [], F(0)
    for u, v in zip(p, q):
        current += u-v
        c.append(current)
    fig, axes = plt.subplots(2, 1, figsize=(7.1, 4.5), sharex=True,
                             gridspec_kw={"height_ratios": [1, 1.05]},
                             layout="constrained")
    top, bottom = axes
    top.axvspan(3, 10, color=TEAL, alpha=.055)
    top.bar([v-.14 for v in x], list(map(float, p)), width=.27,
            label="Original P", color=INK, alpha=.85)
    top.bar([v+.14 for v in x], list(map(float, q)), width=.27,
            label="Reweighted Q", color=TEAL, alpha=.85)
    top.set_ylabel("Probability at atom")
    top.set_title("One interval edit changes every normalized weight", loc="left", fontsize=11)
    top.legend(frameon=False, loc="upper right", ncol=2, fontsize=8)
    top.set_ylim(0, .30)
    top.text(6.4, .277, "Weights at indices [2, 6) doubled", ha="center", fontsize=8, color=TEAL)
    top.grid(axis="y", zorder=0)
    vals = list(map(float, c))
    bottom.stairs([max(0, v) for v in vals[:-1]], x, baseline=0,
                  fill=True, edgecolor="none", color=TEAL, alpha=.25)
    bottom.stairs([min(0, v) for v in vals[:-1]], x, baseline=0,
                  fill=True, edgecolor="none", color=RUST, alpha=.25)
    bottom.step(x, vals, where="post", color=INK, lw=1.6)
    bottom.plot(x, vals, "o", color=INK, ms=3)
    bottom.axhline(0, color=GREY, lw=.8)
    bottom.set_ylabel("CDF difference: $F_P-F_Q$")
    bottom.set_xlabel("Outcome coordinate")
    bottom.set_xticks(x)
    bottom.set_ylim(-.117, .084)
    bottom.set_xlim(-.6, 14.7)
    bottom.grid(axis="y")
    bottom.text(5.2, .061, r"Absolute area $W_1=23/40$", fontsize=9)
    bottom.text(5.2, .038, r"Signed area $A=-11/40$", fontsize=9)
    fig.savefig(FIG / "one_interval.pdf")
    fig.savefig(FIG / "one_interval.png", dpi=180)
    plt.close(fig)
    payload = {
        "coordinates": x, "original_weights": w,
        "reweighted_weights": list(map(str, qw)),
        "cdf_difference_after_atoms": list(map(str, c)),
        "results": {key: str(value) for key, value in oracle.items()},
        "mean_p_minus_q": str(result.mean_p_minus_q),
        "minimum_stop_loss_difference": str(result.minimum_stop_loss_difference),
        "maximum_stop_loss_difference": str(result.maximum_stop_loss_difference),
        "structural_visits": result.work.total_visits,
    }
    (RESULTS / "worked_example.json").write_text(json.dumps(payload, indent=2) + "\n")


def tables_and_counts():
    with (ROOT / "experiments" / "operation_counts.csv").open(newline="") as stream:
        rows = list(csv.DictReader(stream))
    by_scenario = {}
    for row in rows:
        by_scenario.setdefault(row["scenario"], []).append(row)

    fig, axes = plt.subplots(1, 2, figsize=(7.1, 3.25), layout="constrained")
    ax, bx = axes
    for scenario, label, color, marker in [
        ("one_interval_scale", "One interval: tree visits", TEAL, "o"),
        ("eight_branch_interval_scales", "Eight edits: tree visits", RUST, "s"),
    ]:
        group = by_scenario[scenario]
        ax.plot([int(r["n"]) for r in group],
                [int(r["total_visits"]) for r in group],
                marker=marker, color=color, label=label, lw=1.6, ms=4)
    ns = [int(r["n"]) for r in by_scenario["one_interval_scale"]]
    ax.plot(ns, ns, "--", color=GREY, label="Dense scan: coordinates", lw=1.3)
    ax.set_xscale("log", base=2)
    ax.set_yscale("log", base=10)
    ax.set_xticks([256, 4096, 65536], ["256", "4,096", "65,536"])
    ax.set_xlabel("Support size n")
    ax.set_ylabel("Count (units in legend)")
    ax.set_title("Few edits; growing support", loc="left", fontsize=10)
    ax.grid(which="major")
    ax.legend(frameon=False, fontsize=7.2, loc="upper left")

    group = [r for r in by_scenario["vary_point_edits"] if int(r["k"]) > 0]
    ks = [int(r["k"]) for r in group]
    bx.plot(ks, [int(r["total_visits"]) for r in group],
            "o-", color=TEAL, label="Measured tree visits", lw=1.6, ms=4)
    bx.plot(ks, [float(r["bound_shape_g"]) for r in group],
            "--", color=GREY, label=r"$g(n,k)=1+k\log_2(1+n/k)$", lw=1.3)
    bx.set_xscale("log", base=2)
    bx.set_yscale("log", base=10)
    bx.set_xticks([1, 8, 64, 1024], ["1", "8", "64", "1,024"])
    bx.set_xlabel("Point edits across two branches, k")
    bx.set_ylabel("Structural count / bound shape")
    bx.set_title("Fixed support n = 16,384", loc="left", fontsize=10)
    bx.grid(which="major")
    bx.legend(frameon=False, fontsize=7.2, loc="upper left")
    fig.savefig(FIG / "operation_counts.pdf")
    fig.savefig(FIG / "operation_counts.png", dpi=180)
    plt.close(fig)

    index = {(r["scenario"], int(r["n"])): r for r in rows}
    lines = [
        r"\begin{table}[ht]", r"\centering\small",
        r"\caption{Observed structural query visits versus coordinates in a dense scan. "
        r"The aligned-prefix row class has a constant query cost; the general interval class is unaligned.}",
        r"\label{tab:counts}", r"\begin{tabular}{@{}rrrrrr@{}}", r"\toprule",
        r"$n$ & Dense coordinates & Global & Aligned prefix & One interval & Eight edits\\",
        r"\midrule",
    ]
    for n in ns:
        data = [index[(s, n)]["total_visits"] for s in [
            "global_scale", "aligned_prefix_scale", "one_interval_scale", "eight_branch_interval_scales"
        ]]
        lines.append(f"{n:,} & {n:,} & " + " & ".join(data) + r"\\")
    lines += [r"\bottomrule", r"\end{tabular}", r"\end{table}"]
    (RESULTS / "benchmark_table.tex").write_text("\n".join(lines) + "\n")

    main = json.loads((ROOT / "experiments" / "validation.json").read_text())
    audit = json.loads((RESULTS / "independent_audit.json").read_text())
    vlines = [
        r"\begin{table}[ht]", r"\centering\small",
        r"\caption{Recorded validation. Exhaustive audit pairs are included in its pair total.}",
        r"\label{tab:validation}", r"\begin{tabular}{@{}lrr@{}}", r"\toprule",
        r"Check & Main suite & Independent audit\\", r"\midrule",
        f"Exact version-pair comparisons & {main['exact_version_pair_comparisons']:,} & {audit['independent_exact_comparisons']:,}" + r"\\",
        f"Randomized branching edits & {main['random_branching_updates']:,} & {audit['branching_edits']:,}" + r"\\",
        f"Zero-total rejection checks & Covered & {audit['zero_total_rejections']:,}" + r"\\",
        f"Repeated persistent replays & {main['persistent_replays']:,} & ---" + r"\\",
        r"Outcome & Pass & Pass\\", r"\bottomrule", r"\end{tabular}", r"\end{table}",
    ]
    (RESULTS / "validation_table.tex").write_text("\n".join(vlines) + "\n")


if __name__ == "__main__":
    worked_example()
    tables_and_counts()
    print("Generated two PDF/PNG figures, two LaTeX tables, and exact worked_example.json.")
