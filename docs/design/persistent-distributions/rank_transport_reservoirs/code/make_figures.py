#!/usr/bin/env python3
"""Rebuild paper figures and the result section from the shipped raw evidence.

Requires matplotlib only. The reference structure, tests and experiments use
the Python standard library. Run this after tests/experiments to refresh the
paper's numerical tables. No timing speedups or untested metrics are inferred.
"""
from __future__ import annotations

import csv
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

ROOT = Path(__file__).resolve().parents[1]
FIG = ROOT / "figures"
FIG.mkdir(exist_ok=True)
RESULTS = ROOT / "results"
plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 9,
    "axes.spines.top": False, "axes.spines.right": False,
    "axes.labelcolor": "#153447", "text.color": "#153447",
    "xtick.color": "#153447", "ytick.color": "#153447",
    "pdf.fonttype": 42, "ps.fonttype": 42,
})


def save(fig, name):
    fig.savefig(FIG / f"{name}.pdf", bbox_inches="tight")
    fig.savefig(FIG / f"{name}.png", bbox_inches="tight", dpi=180)
    plt.close(fig)


def schematic():
    fig, ax = plt.subplots(figsize=(7.0, 2.65))
    common, removed, added = "#BFDCD7", "#EAC0A9", "#B8D6EF"
    rows = [(2.6, "Old population A", set(range(8))),
            (1.8, "New population B", set(range(3, 11))),
            (0.8, "Old sample S", {1, 4, 6}),
            (0.0, "New sample T", {4, 6, 9})]
    for y, label, values in rows:
        ax.text(-0.55, y + .26, label, ha="right", va="center", fontsize=9)
        for x in range(12):
            color = "#F5F6F7"
            if x in values:
                color = removed if x < 3 else added if x >= 8 else common
            ax.add_patch(Rectangle((x, y), .88, .52, facecolor=color,
                                   edgecolor="#D4DCE0", linewidth=.7))
            if x in values:
                ax.text(x + .44, y + .26, str(x), ha="center", va="center")
    ax.annotate("", xy=(9.44, .52), xytext=(1.44, .8),
                arrowprops={"arrowstyle": "->", "color": "#B85732", "lw":1.6,
                            "connectionstyle":"arc3,rad=.13"})
    ax.text(5.6, -.43, "Exclusive-rank map: 0 → 8, 1 → 9, 2 → 10; common keys stay fixed",
            ha="center", fontsize=8)
    ax.set_xlim(-4.0, 12.2)
    ax.set_ylim(-.6, 3.2)
    ax.set_axis_off()
    save(fig, "rank_transport_example")


def read_rows(name):
    with (RESULTS / name).open(newline="") as stream:
        return list(csv.DictReader(stream))


def scaling(rows):
    heights = [int(r["height"]) for r in rows]
    bridge = [int(r["bridge_visits"]) for r in rows]
    refresh = [float(r["mean_refresh_visits"]) for r in rows]
    expected = [float(r["expected_replacements"]) for r in rows]
    realized = [float(r["mean_actual_replacements"]) for r in rows]
    fig, axes = plt.subplots(1, 2, figsize=(7.0, 2.8))
    ax = axes[0]
    ax.plot(heights, refresh, "o-", color="#007F86", label="Refresh, mean")
    ax.plot(heights, bridge, "s-", color="#396A9B", label="Bridge compilation")
    ax.set_ylabel("Visited tree blocks")
    ax.set_title("Counted structural work", loc="left", fontsize=10, weight="bold")
    ax.set_ylim(0, 205)
    ax.legend(frameon=False, fontsize=8, loc="upper left")
    ax = axes[1]
    ax.plot(heights, expected, "--", color="#153447", label="Exact expectation")
    ax.plot(heights, realized, "o-", color="#B85732", label="40-sample mean")
    ax.set_ylabel("Replaced sample records")
    ax.set_ylim(0, 3.3)
    ax.set_title("Actual sample changes", loc="left", fontsize=10, weight="bold")
    ax.legend(frameon=False, fontsize=8, loc="lower left")
    for ax in axes:
        ax.set_xticks(heights)
        ax.set_xticklabels([f"$2^{{{h}}}$" for h in heights])
        ax.set_xlabel("Universe size U")
        ax.grid(axis="y", color="#DFE5E8", linewidth=.6)
    fig.tight_layout(w_pad=2.2)
    save(fig, "scaling")


def result_section(rows):
    verification = json.loads((RESULTS / "verification.json").read_text())
    if not verification["passed"]:
        raise RuntimeError("Refusing to publish a successful result section after test failure")
    c = verification["counts"]
    lines = [r"% Generated from results/verification.json and scaling_summary.csv.",
             r"\subsection{Exact laws and persistence checks}",
             "The test runner enumerates the production implementation's random-integer",
             "branches, replaying each possible ticket and accumulating exact rational",
             "probabilities. This is an executable check of the actual transition code,",
             "rather than a simulation of a separate mathematical kernel.",
             f"For all population pairs on a four-key universe and every feasible sample",
             f"size, it verified {c['exact_transition_laws']:,} laws through",
             f"{c['exact_conditional_kernels']:,} conditional kernels and",
             f"{c['exact_transition_random_leaves']:,} random execution leaves.",
             f"The cases include {c['growing_transition_laws']:,} growth laws and",
             f"{c['nongrowing_transition_laws']:,} non-growing laws. Every output law was exactly",
             "uniform; the expected replacement count and whole-sample agreement matched",
             "the proved formulas as rational numbers. No goodness-of-fit threshold is used.",
             "", r"\begin{table}[ht]\centering\small",
             r"\caption{Verification actually executed in the supplied artifact.}",
             r"\begin{tabularx}{\linewidth}{@{}Xr@{}}\toprule",
             r"Check & Count\\\midrule"]
    entries = [
        ("Exact transition laws", "exact_transition_laws"),
        ("Conditional transition kernels", "exact_conditional_kernels"),
        ("Exact initial-sample laws", "initial_sampler_laws"),
        ("Equal-size transitions with a forbidden RNG", "equal_size_rng_free_transitions"),
        ("Branching interval edits and canonical reconstructions", "canonical_rebuild_checks"),
        ("Branching sample refreshes", "random_branching_refreshes"),
        ("Complement-selection checks", "complement_select_checks"),
        ("Exact directed support-difference checks", "support_difference_pairs"),
    ]
    lines += [f"{title} & {c[key]:,}" + r"\\" for title, key in entries]
    lines += [r"\bottomrule\end{tabularx}\end{table}",
              "", f"All {verification['test_methods']} test methods passed with zero failures or errors.",
              "The branching tests compare explicit-set semantics, verify old roots",
              "after later updates, and check exact deletion and insertion lists.",
              "Canonical reconstruction uses unrelated insertion orders, so equality is",
              "tested independently of shared construction history.",
              "", r"\subsection{Instrumented scaling experiment}",
              "For each $U=2^H$, with even $H$ from 8 through 20, the experiment uses",
              r"\[A=[0,U/2),\quad B=[d,U/2+d),\quad",
              r"s=\lfloor\sqrt U\rfloor,\quad d=s+3.\]",
              "The offset by three avoids making every difference boundary dyadic.",
              "There are 40 independent initial samples at each size, with a fresh",
              "arena per trial. Initialization, bridge compilation, and refresh are",
              "counted separately. The expected number of replacements is $sd/(U/2)$.",
              "", r"\begin{table}[ht]\centering\small",
              r"\caption{Observed tree visits and replacement counts. The last two columns",
              "give input-record counts for the explicitly named baseline interfaces;",
              "they are not commensurable CPU timings or measured speedup factors.}",
              r"\label{tab:experiment}",
              r"\begin{tabular}{@{}rrrrrrr@{}}\toprule",
              r"$U$ & $s$ & Bridge & Mean refresh & Mean $K$ & Scan $s$ & Edits $2d$\\",
              r"\midrule"]
    for r in rows:
        lines.append(
            f"{int(r['universe_size']):,} & {int(r['sample_size']):,} & "
            f"{int(r['bridge_visits'])} & {float(r['mean_refresh_visits']):.3f} & "
            f"{float(r['mean_actual_replacements']):.3f} & "
            f"{int(r['literal_sample_scan_items']):,} & {int(r['recordwise_support_edits']):,}"
            + r"\\")
    lines += [r"\bottomrule\end{tabular}\end{table}",
              "", r"\begin{figure}[ht]\centering",
              r"\includegraphics[width=\linewidth]{../figures/scaling.pdf}",
              r"\caption{Measured structural work and sample changes. The plotted means",
              "use 40 samples per size; their fluctuations are expected. Exact laws",
              "are checked separately, and the asymptotic conclusion follows from the proof.}",
              r"\label{fig:scaling}\end{figure}",
              "", "The counters distinguish tree visits, dictionary probes, allocations, and",
              "random-integer calls. They do not claim a wall-clock speed advantage.",
              "Emitting a key from a full block still costs output work even if only",
              "one tree block was visited; the theorem includes that cost through $K$.",
              "All equal-size refreshes in this experiment used zero new random draws.",
              "The full trial data, initializer costs, and seeds are supplied as CSV/JSON.",
              "", r"\subsection{Large compressed inputs and growth accounting}",
              "A deterministic structural stress case represents a legal sample of",
              r"$2^{38}=274{,}877{,}906{,}944$ members inside a universe of size $2^{40}$",
              "as a compressed interval. A disjoint population replacement leaves that",
              f"sample untouched: bridge compilation visits {c['compressed_no_hit_bridge_visits']} blocks,",
              f"refresh visits {c['compressed_no_hit_refresh_visits']} blocks, no sample keys are enumerated,",
              "and the same sample root is returned. This sample was deliberately",
              "constructed; it is not presented as an enormous uniformly generated sample",
              "or as a distributional experiment. It witnesses the realized-work bound",
              "without a hidden scan over sample cardinality.",
              "", "A separate growth experiment records hypergeometric CDF terms, binomial",
              "calls, large-integer arithmetic operations, and maximum intermediate",
              "bit widths. These remain separate from structural visits. Requested",
              "random-range widths are recorded; internal rejection-sampling bits are",
              "not measured. The growth data therefore does not disguise a high-cost",
              "exact combinatorial primitive as one unit of work."]
    (ROOT / "paper" / "verification_results.tex").write_text("\n".join(lines) + "\n")


def main():
    rows = read_rows("scaling_summary.csv")
    schematic()
    scaling(rows)
    result_section(rows)
    print("Rebuilt two figures and paper/verification_results.tex from validated results.")


if __name__ == "__main__":
    main()
