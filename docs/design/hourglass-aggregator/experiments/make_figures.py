"""Draws the two measurement figures of the paper from the CSV files.

    python3 experiments/make_figures.py experiments/results paper

Plain matplotlib; no other dependency.
"""

import csv
import os
import sys

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

FOCAL = "#1F5FBF"        # Hourglass
DARK = "#4D4D4D"         # tournament tree over slots
LIGHT = "#A6A6A6"        # radix heap with redistribution
NAMES = {
    "hourglass": "Hourglass",
    "slot_tree": "slot tournament tree",
    "radix": "radix heap, redistributing",
    "two_stacks": "Two-Stacks",
}
COLORS = {"hourglass": FOCAL, "slot_tree": DARK, "radix": LIGHT, "two_stacks": "black"}


def style():
    plt.rcParams.update({
        "font.size": 9, "axes.titlesize": 9, "axes.labelsize": 9,
        "legend.fontsize": 8, "xtick.labelsize": 7, "ytick.labelsize": 7,
        "axes.spines.top": False, "axes.spines.right": False,
        "xtick.direction": "out", "ytick.direction": "out",
        "legend.frameon": False, "axes.titleweight": "regular", "axes.titlelocation": "left",
        "savefig.dpi": 400, "savefig.bbox": "standard", "font.family": "DejaVu Sans",
    })


def read(path):
    with open(path, newline="") as f:
        return list(csv.DictReader(f))


def letter(ax, s):
    ax.text(-0.02, 1.07, s, transform=ax.transAxes, fontsize=10, fontweight="bold",
            ha="right", va="bottom")


def pow2_ticks(ax, exps):
    ax.set_xscale("log", base=2)
    ax.set_xticks([2 ** e for e in exps])
    ax.set_xticklabels(["$2^{%d}$" % e for e in exps])
    ax.minorticks_off()


def figure_scaling(results):
    """Monoid operations per value against the number of live values."""
    rows = read(os.path.join(results, "steady_state.csv"))
    panels = [("fifo", "equal (FIFO)"), ("jitter", "within 25 %"),
              ("uniform", "uniform"), ("loguniform", "log-uniform")]
    fig, axes = plt.subplots(1, 4, figsize=(7.2, 2.5), sharey=True, layout="constrained")
    for ax, (kind, title), tag in zip(axes, panels, "abcd"):
        for st in ("slot_tree", "radix", "hourglass", "two_stacks"):
            pts = [(float(r["mean_live"]), float(r["ops_per_item"])) for r in rows
                   if r["workload"] == kind and r["structure"] == st]
            if not pts:
                continue
            pts.sort()
            xs, ys = zip(*pts)
            if st == "two_stacks":       # coincides with the Hourglass: open markers on top
                ax.plot(xs, ys, linestyle="none", marker="o", markersize=4.2, markerfacecolor="none",
                        markeredgecolor="black", markeredgewidth=0.7, zorder=4, label=NAMES[st])
            else:
                ax.plot(xs, ys, color=COLORS[st], linewidth=2.0 if st == "hourglass" else 1.2,
                        marker="o", markersize=2.6 if st == "hourglass" else 2.0,
                        zorder=3 if st == "hourglass" else 2, label=NAMES[st])
        ax.set_title(title)
        pow2_ticks(ax, [4, 8, 12, 16])
        ax.set_xlim(2 ** 3.2, 2 ** 18.8)
        ax.set_ylim(0, 40)
        ax.set_yticks([0, 10, 20, 30, 40])
        letter(ax, tag)
    axes[0].set_ylabel("monoid operations per value")
    fig.supxlabel("live values", fontsize=9)
    # series names once: direct labels in the last panel, Two-Stacks keyed in the first
    axes[3].text(2 ** 18.6, 35.0, NAMES["slot_tree"], color=DARK, fontsize=8, ha="right")
    axes[3].text(2 ** 18.6, 13.0, "radix heap,\nredistributing", color="#7A7A7A", fontsize=8, ha="right")
    axes[3].text(2 ** 18.6, 1.6, NAMES["hourglass"], color=FOCAL, fontsize=8, ha="right")
    handles, labels = axes[0].get_legend_handles_labels()
    k = labels.index(NAMES["two_stacks"])
    axes[0].legend([handles[k]], [labels[k]], loc="upper left", handletextpad=0.2, borderaxespad=0.2)
    return fig


def figure_ratio_and_time(results):
    """(a) operations against the lifetime ratio; (b, c) C++ time per value."""
    ratio = read(os.path.join(results, "ratio_sweep.csv"))
    cpp = read(os.path.join(results, "cpp_bench.csv"))
    fig = plt.figure(figsize=(7.2, 2.5), layout="constrained")
    grid = fig.add_gridspec(1, 3)
    ax_a = fig.add_subplot(grid[0])
    ax_b = fig.add_subplot(grid[1])
    ax_c = fig.add_subplot(grid[2], sharey=ax_b)
    axes = [ax_a, ax_b, ax_c]
    ax = axes[0]
    for st in ("slot_tree", "radix", "hourglass"):
        pts = sorted((int(r["log2_rho"]), float(r["ops_per_item"])) for r in ratio if r["structure"] == st)
        xs, ys = zip(*pts)
        ax.plot(xs, ys, color=COLORS[st], linewidth=2.0 if st == "hourglass" else 1.2, marker="o",
                markersize=2.6 if st == "hourglass" else 2.0, zorder=3 if st == "hourglass" else 2)
    ax.set_ylim(0, 27)
    ax.set_xlim(-1.5, 41.5)
    ax.set_xticks([0, 10, 20, 30, 40])
    ax.set_xticklabels(["1", "$2^{10}$", "$2^{20}$", "$2^{30}$", "$2^{40}$"])
    ax.set_xlabel("longest / shortest lifetime")
    ax.set_ylabel("monoid operations per value")
    ax.set_title("about 4,100 live values")
    ax.text(40, 20.6, NAMES["slot_tree"], color=DARK, fontsize=8, ha="right")
    ax.text(40, 12.2, "radix heap,\nredistributing", color="#7A7A7A", fontsize=8, ha="right")
    ax.text(40, 1.0, NAMES["hourglass"], color=FOCAL, fontsize=8, ha="right")
    letter(ax, "a")
    for ax, monoid, title, tag in ((axes[1], "top32", "C++, top-32 merge", "b"),
                                   (axes[2], "sketch4096", "C++, 4 kB sketch union", "c")):
        for st in ("slot_tree", "hourglass"):
            pts = sorted((float(r["mean_live"]), float(r["ns_per_item"]) / 1000.0) for r in cpp
                         if r["monoid"] == monoid and r["workload"] == "loguniform" and r["structure"] == st)
            xs, ys = zip(*pts)
            ax.plot(xs, ys, color=COLORS[st], linewidth=2.0 if st == "hourglass" else 1.2, marker="o",
                    markersize=2.6 if st == "hourglass" else 2.0, zorder=3 if st == "hourglass" else 2)
            ax.text(xs[-1] * 1.25, ys[-1], NAMES[st] if st == "hourglass" else "slot tree",
                    color=COLORS[st], fontsize=8, va="center")
        ax.set_title(title)
        ax.set_yscale("log")
        ax.set_xlabel("live values")
        letter(ax, tag)
    axes[1].set_ylabel("time per value (µs)")
    pow2_ticks(axes[1], [8, 12, 16])
    axes[1].set_xlim(2 ** 6.5, 2 ** 22.8)
    pow2_ticks(axes[2], [8, 10, 12, 14])
    axes[2].set_xlim(2 ** 6.5, 2 ** 18.6)
    axes[1].set_ylim(0.45, 12)
    axes[1].set_yticks([0.5, 1, 2, 4, 8])
    axes[1].set_yticklabels(["0.5", "1", "2", "4", "8"])
    axes[1].minorticks_off()
    axes[2].tick_params(labelleft=False)
    return fig


def main(results, out):
    style()
    for name, make in (("fig_scaling.png", figure_scaling), ("fig_ratio_time.png", figure_ratio_and_time)):
        fig = make(results)
        fig.savefig(os.path.join(out, name))
        plt.close(fig)
        print("wrote", os.path.join(out, name))


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "experiments/results",
         sys.argv[2] if len(sys.argv) > 2 else "paper")
