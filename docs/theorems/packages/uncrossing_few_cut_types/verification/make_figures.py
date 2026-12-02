"""
make_figures.py -- figures for "Uncrossing wires with few cut types".

Run:  python3 make_figures.py     (writes fig_atlas.png and fig_planar.png into ../paper)
Needs numpy and matplotlib; reads bounds_table.csv and four_wire_atlas.csv written by verify_numeric.py.
"""
import csv
import math
import os

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
PAPER = os.path.join(HERE, "..", "paper")

BLUE, ORANGE, GREY, DARK = "#1f5fa8", "#c8641e", "#8a8a8a", "#222222"


def plain_style():
    plt.rcParams.update({
        "font.size": 9, "axes.titlesize": 9, "axes.labelsize": 9, "legend.fontsize": 8,
        "xtick.labelsize": 7, "ytick.labelsize": 7, "axes.spines.top": False,
        "axes.spines.right": False, "legend.frameon": False, "savefig.dpi": 400,
        "savefig.bbox": "tight", "axes.titlelocation": "left",
    })


def fig_atlas():
    rows = list(csv.DictReader(open(os.path.join(HERE, "four_wire_atlas.csv"))))
    x = np.arange(1, len(rows) + 1)
    lower = np.array([float(r["lower"]) for r in rows])
    fusion = np.array([float(r["fusion"]) for r in rows])
    exact = np.array([float(r["exact"]) if r["exact"] else np.nan for r in rows])
    fig, ax = plt.subplots(figsize=(6.6, 3.0))
    for xi, lo, fu in zip(x, lower, fusion):
        if fu - lo > 1e-4:
            ax.plot([xi, xi], [lo, fu], color=GREY, lw=0.8, zorder=1)
    ax.plot(x, fusion, "o", color=GREY, ms=5.5, mfc="white", mew=1.1, zorder=3,
            label="two-term crossings only")
    ax.plot(x, exact, "o", color=BLUE, ms=4.5, zorder=4, label="exact value (this paper)")
    ax.plot(x, lower, "_", color=DARK, ms=11, mew=1.3, zorder=5, label="semidefinite lower bound")
    open_cls = [i for i, r in enumerate(rows) if not r["exact"]]
    for i in open_cls:
        ax.plot([x[i]], [4 / 3 ** 0.5], "v", color=ORANGE, ms=5, zorder=4)
        ax.text(x[i], 2.20, "open:\n$\\upsilon\\leq4/\\sqrt{3}$", fontsize=8, color=ORANGE, ha="center", va="top")
    ax.set_xticks(x)
    ax.set_xticklabels([f"{r['cls']}\n{r['types']}" for r in rows])
    ax.set_xlabel("class of cut families (first row) and its number of cut types (second row)")
    ax.set_ylabel(r"rank exponent $\upsilon$")
    ax.set_ylim(1.85, 4.15)
    ax.set_xlim(0.4, len(rows) + 0.6)
    ax.legend(loc="upper right")
    ax.set_title("Four equal wires: all 15 classes of families of separating cuts")
    return fig


def fig_planar():
    rows = list(csv.DictReader(open(os.path.join(HERE, "bounds_table.csv"))))
    scheme = {}
    for r in rows:
        if r["family"].startswith("planar family k=") and "unequal" not in r["family"] and r["rho_scheme"]:
            k = int(r["family"].split("=")[1])
            scheme[k] = float(r["rho_scheme"]) / k
    ks = np.arange(2, 13)
    fig, ax = plt.subplots(figsize=(3.5, 2.9))
    ax.plot(ks, np.ones_like(ks, float), color=GREY, lw=1.2, marker="o", ms=3)
    ax.plot(ks, 1 / (ks * np.sin(np.pi / (2 * ks))), color=BLUE, lw=1.6, marker="o", ms=3)
    ax.plot(ks, 1 / np.sqrt(ks), color=ORANGE, lw=1.6, marker="o", ms=3)
    exact = [k for k in scheme if k <= 4]
    ax.plot(exact, [scheme[k] for k in exact], "D", color=BLUE, ms=5.5, mfc="white", mew=1.2, zorder=6)
    rest = [k for k in scheme if k > 4]
    ax.plot(rest, [scheme[k] for k in rest], "^", color=DARK, ms=5, mfc="white", mew=1.0, zorder=6)
    ax.axhline(2 / math.pi, color=BLUE, lw=0.6, ls=(0, (4, 3)))
    ax.text(12.1, 2 / math.pi - 0.035, r"$2/\pi$", color=BLUE, fontsize=8, ha="right", va="top")
    ax.text(12.1, 1.02, "one cut", color=GREY, fontsize=8, ha="right", va="bottom")
    ax.text(12.1, 0.665, "planar cuts, lower bound", color=BLUE, fontsize=8, ha="right", va="bottom")
    ax.text(12.1, 0.38, r"all $2^{k-1}$ cuts: $1/\sqrt{k}$", color=ORANGE, fontsize=8, ha="right", va="bottom")
    ax.annotate("attained for $k\\leq4$", xy=(4, scheme.get(4, 0.653)), xytext=(2.6, 0.87), fontsize=8, color=BLUE,
                arrowprops=dict(arrowstyle="-", color=BLUE, lw=0.7, shrinkB=4))
    if rest:
        ax.annotate("best scheme found", xy=(rest[0], scheme[rest[0]]), xytext=(6.0, 0.775), fontsize=8, color=DARK,
                    arrowprops=dict(arrowstyle="-", color=DARK, lw=0.7, shrinkB=4))
    ax.set_xlabel("number of wires $k$")
    ax.set_ylabel(r"rank exponent per wire, $\upsilon/k$")
    ax.set_xticks(range(2, 13, 2))
    ax.set_xlim(1.6, 12.4)
    ax.set_ylim(0.2, 1.1)
    ax.set_title("Uncrossing $k$ equal wires")
    return fig


if __name__ == "__main__":
    plain_style()
    os.makedirs(PAPER, exist_ok=True)
    f1 = fig_atlas()
    f1.savefig(os.path.join(PAPER, "fig_atlas.png"))
    f2 = fig_planar()
    f2.savefig(os.path.join(PAPER, "fig_planar.png"))
    print("wrote fig_atlas.png, fig_planar.png")
