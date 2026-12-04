#!/usr/bin/env python3
"""Generate publication-ready PDF/PNG figures from measured results and exact curves.

Run ``python3 code/benchmark.py`` first, then ``python3 code/make_figures.py``.
All counter/timing points come from results/benchmark.json. Cost curves are
deterministic exact-rational evaluations of the stated small example.
"""
from __future__ import annotations

import json
from fractions import Fraction as Q
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import ScalarFormatter

from saturation_tree import Event, SaturationTree

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "figures"
NAVY = "#223b58"
TEAL = "#008879"
ORANGE = "#ba6623"
GRAY = "#687483"

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 9,
    "axes.titlesize": 10,
    "axes.labelsize": 9,
    "legend.fontsize": 7.5,
    "xtick.labelsize": 8,
    "ytick.labelsize": 8,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.edgecolor": "#6b7280",
    "axes.linewidth": 0.6,
    "grid.color": "#dce0e5",
    "grid.linewidth": 0.5,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "savefig.facecolor": "white",
})


def save(fig, name):
    OUT.mkdir(parents=True, exist_ok=True)
    fig.savefig(OUT / f"{name}.pdf", bbox_inches="tight")
    fig.savefig(OUT / f"{name}.png", bbox_inches="tight", dpi=200)
    plt.close(fig)


def log_axes(ax, xs):
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ticks = xs[::2]
    if ticks[-1] != xs[-1]:
        ticks.append(xs[-1])
    ax.set_xticks(ticks)
    ax.set_xticklabels([f"{x:,}" for x in ticks])
    ax.set_xlabel("Number of events")
    ax.grid(which="major", alpha=0.8)
    ax.set_axisbelow(True)


def complexity(rows):
    xs = [r["event_count"] for r in rows]
    fig, axes = plt.subplots(1, 2, figsize=(7.2, 3.2))
    ax = axes[0]
    ax.plot(xs, [r["update_profile_visits"] for r in rows], "o-",
            color=NAVY, lw=1.7, ms=3.7, label="Profile node visits")
    ax.plot(xs, [r["update_profile_nodes"] for r in rows], "s-",
            color=TEAL, lw=1.5, ms=3.5, label="Profile nodes constructed")
    ax.plot(xs, [r["direct_event_steps"] for r in rows], ":",
            color=GRAY, lw=1.5, label="Full replay: event steps")
    ax.set_title("(a) First-event replacement", loc="left", pad=9)
    ax.set_ylabel("Recorded work units")
    log_axes(ax, xs)
    ax.legend(loc="upper left", frameon=False)
    ax = axes[1]
    ax.plot(xs, [r["direct_event_steps"] for r in rows], "o:",
            color=GRAY, lw=1.5, ms=3.2, label="Direct replay: event steps")
    ax.plot(xs, [r["query_total_visits"] for r in rows], "o-",
            color=ORANGE, lw=1.7, ms=3.7, label="Indexed query: node visits")
    ax.set_title("(b) Whole-run cost evaluation", loc="left", pad=9)
    log_axes(ax, xs)
    ax.legend(loc="upper left", frameon=False)
    fig.subplots_adjust(left=.09, right=.985, bottom=.25, top=.86, wspace=.28)
    fig.suptitle("Measured work on histories with one cost knot per event",
                 x=.09, ha="left", fontsize=11, fontweight="bold", y=.99)
    fig.text(.09, .035,
             "Each edit shifts every knot. Node visits, node constructions, and replayed events are distinct work units.",
             fontsize=7, color=GRAY)
    save(fig, "complexity")


def timing(rows, raw):
    xs = [r["event_count"] for r in rows]
    fig, ax = plt.subplots(figsize=(6.9, 3.25))
    definitions = [
        ("update", "update_median_seconds", NAVY, "First-event edit"),
        ("query", "query_median_seconds", TEAL, "Indexed whole-run query"),
        ("direct_replay", "replay_median_seconds", ORANGE, "Direct whole-run replay"),
    ]
    for key, median, color, label in definitions:
        ys = [1000*r[median] for r in rows]
        lows = [1000*r[key]["minimum_seconds"] for r in raw]
        highs = [1000*r[key]["maximum_seconds"] for r in raw]
        ax.fill_between(xs, lows, highs, color=color, alpha=.10, linewidth=0)
        ax.plot(xs, ys, "o-", color=color, lw=1.6, ms=3.5, label=label)
    log_axes(ax, xs)
    ax.set_ylabel("Milliseconds per operation")
    ax.set_title("Python reference timings with exact rational arithmetic",
                 loc="left", pad=11, fontweight="bold", fontsize=11)
    ax.legend(loc="upper left", frameon=False)
    fig.subplots_adjust(left=.12, right=.985, bottom=.25, top=.87)
    fig.text(.12, .045,
             "Medians of repeated batches; shading shows observed minima and maxima. Different operations are shown.\n"
             "Timings include Python and rational-arithmetic overhead and are not asymptotic evidence.",
             fontsize=7, color=GRAY, linespacing=1.6)
    save(fig, "timings")


def cost_profiles():
    capacity = 6
    events = [Event(b=-1, low=0, high=capacity, holding=1)] * (capacity+1)
    base = SaturationTree.from_events(events)
    changed = base.replace(0, Event(a=Q(3, 2), b=-1, low=0,
                                   high=capacity, holding=1))
    # Exact rational abscissae, including every knot of both curves.
    xx = sorted(set(Q(j, 40) for j in range(-20, 321)) |
                {k[0] for k in base.profile().breakpoints()} |
                {k[0] for k in changed.profile().breakpoints()})
    x = list(map(float, xx))
    fbase = [float(base.run(t)[1]) for t in xx]
    fchanged = [float(changed.run(t)[1]) for t in xx]
    assert all(base.terminal(t) == changed.terminal(t) == 0 for t in xx)
    fig, axes = plt.subplots(2, 1, sharex=True, figsize=(6.9, 3.9),
                             gridspec_kw={"height_ratios": [1, 2.4]})
    ax = axes[0]
    ax.plot(x, [0]*len(x), color=NAVY, lw=2)
    ax.set_ylim(-.7, 1.2)
    ax.set_yticks([0])
    ax.set_ylabel("Final state")
    ax.text(.02, .80, "Both histories end at zero for every initial state",
            transform=ax.transAxes, color=NAVY, fontsize=9)
    ax.grid(axis="y", alpha=.65)
    ax = axes[1]
    ax.plot(x, fbase, color=NAVY, lw=1.9,
            label="Original: seven events, first gain 1")
    ax.plot(x, fchanged, color=TEAL, lw=1.8, linestyle="--",
            label="Edited: first gain 3/2")
    for tree, color, marker in [(base, NAVY, "o"), (changed, TEAL, "s")]:
        knots = tree.profile().breakpoints()
        kx = [float(k[0]) for k in knots]
        ky = [float(tree.run(k[0])[1]) for k in knots]
        ax.scatter(kx, ky, s=20, marker=marker, color=color, edgecolors="white", linewidths=.6, zorder=4)
    ax.set_xlabel("Initial state $x$")
    ax.set_ylabel("Accumulated holding cost")
    ax.set_xlim(-.5, 8)
    ax.set_ylim(-1.5, 23)
    ax.set_xticks(range(0, 9))
    ax.grid(alpha=.7)
    ax.legend(loc="upper left", frameon=False)
    fig.suptitle("A constant terminal state can hide a growing cost profile",
                 x=.12, ha="left", fontweight="bold", fontsize=11, y=.99)
    fig.subplots_adjust(left=.12, right=.985, top=.88, bottom=.18, hspace=.18)
    fig.text(.12, .025,
             "Each event applies clip(x - 1, 0, 6) and charges its output. Markers are genuine cost knots.\n"
             "Replacing the first gain by 3/2 shifts all seven knots: $F_{\\rm edited}(x)=F_{\\rm original}(3x/2)$.",
             fontsize=7.5, color=GRAY, linespacing=1.7)
    save(fig, "cost_profiles")


def main():
    data = json.loads((ROOT / "results" / "benchmark.json").read_text())
    complexity(data["rows"])
    timing(data["rows"], data["raw_timings"])
    cost_profiles()
    print("Wrote complexity, timings, and cost_profiles as PDF and PNG.")


if __name__ == "__main__":
    main()
