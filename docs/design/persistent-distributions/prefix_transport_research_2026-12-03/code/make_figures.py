"""Create the paper's vector figures from exact data and recorded counters."""
from fractions import Fraction as Q
from pathlib import Path
import csv

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "figures"
OUT.mkdir(exist_ok=True)
plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 10,
    "axes.spines.top": False, "axes.spines.right": False,
    "axes.labelcolor": "#24344a", "text.color": "#17283d",
    "axes.titleweight": "bold", "savefig.bbox": "tight",
    "pdf.fonttype": 42,
})
BLUE, ORANGE, GREY = "#226b9d", "#cb7145", "#7b8794"


def save(fig, name):
    fig.savefig(OUT / (name + ".pdf"))
    fig.savefig(OUT / (name + ".png"), dpi=180)
    plt.close(fig)


def example():
    x = np.arange(8)
    a = np.array([2, 2, 1, 1, 1, 1, 2, 2]) / 12
    b = np.array([1, 1, 2, 2, 2, 2, 1, 1]) / 12
    d = np.cumsum(a - b)
    fig, axes = plt.subplots(1, 3, figsize=(10.4, 2.8), constrained_layout=True)
    axes[0].bar(x - .18, a, width=.36, color=BLUE, label="Version P")
    axes[0].bar(x + .18, b, width=.36, color=ORANGE, label="Version Q")
    axes[0].set(title="Three interval edits", xlabel="Coordinate", ylabel="Probability")
    axes[0].legend(frameon=False, fontsize=8)
    axes[1].step(x, d, where="post", color=BLUE)
    axes[1].fill_between(x, d, 0, where=d >= 0, step="post", color=BLUE, alpha=.22)
    axes[1].fill_between(x, d, 0, where=d <= 0, step="post", color=ORANGE, alpha=.26)
    axes[1].axhline(0, color=GREY, lw=.7)
    axes[1].set(title=r"Exact cost $W_1=2/3$", xlabel="Coordinate", ylabel=r"CDF difference $F_P-F_Q$")
    phi = [0, -1, -2, -3, -3, -2, -1, 0]
    axes[2].plot(x, phi, "o-", color=BLUE, ms=4)
    axes[2].set(title="Optimal dual certificate", xlabel="Coordinate", ylabel=r"Potential $\varphi$")
    for ax in axes:
        ax.set_xticks([0, 2, 4, 6, 7])
        ax.grid(axis="y", alpha=.13)
    save(fig, "worked_example")


def counts():
    with (ROOT / "results/dense_ranges.csv").open() as f:
        dense = list(csv.DictReader(f))
    with (ROOT / "results/edit_sweep.csv").open() as f:
        sweep = list(csv.DictReader(f))
    fig, ax = plt.subplots(1, 2, figsize=(9.8, 3.7), constrained_layout=True)
    n = [int(r["n"]) for r in dense]
    ax[0].loglog(n, [int(r["counted_work"]) for r in dense], "o-", color=BLUE,
                 label="PrefixTransport structural visits")
    ax[0].loglog(n, [int(r["scan_gaps"]) for r in dense], "s--", color=ORANGE,
                 label="Sorted scan: coordinate gaps")
    ax[0].set(title="Three dense range edits", xlabel="Number of support coordinates n",
              ylabel="Counted work units")
    ax[0].legend(frameon=False, fontsize=8)
    k = [int(r["k"]) for r in sweep]
    ax[1].loglog(k, [int(r["counted_work"]) for r in sweep], "o-", color=BLUE,
                 label="Measured structural visits")
    ax[1].loglog(k, [float(r["history_envelope"]) for r in sweep], "--", color=GREY,
                 label=r"Shape reference: $1+k\log_2(1+n/k)$")
    ax[1].set(title="Overlapping edits, n = 16,384", xlabel="Total edits on the two branches k",
              ylabel="Counted work units")
    ax[1].legend(frameon=False, fontsize=8)
    for a in ax:
        a.grid(which="major", alpha=.15)
    save(fig, "structural_work")


if __name__ == "__main__":
    example()
    counts()
    print("Wrote worked_example and structural_work as PDF and PNG")
