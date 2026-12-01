#!/usr/bin/env python3
"""Generate the paper's static figures from exact formulas and saved diagnostics."""
from __future__ import annotations

import json
from math import log
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.special import ndtr

from verify_entanglement import numerical_row

ROOT = Path(__file__).resolve().parents[1]
FIG = ROOT / "figures"
FIG.mkdir(exist_ok=True)
plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 10,
    "axes.spines.top": False, "axes.spines.right": False,
    "axes.labelcolor": "#22313b", "text.color": "#22313b",
    "axes.titlesize": 11, "legend.frameon": False,
    "pdf.fonttype": 42, "ps.fonttype": 42,
})
COLORS = ["#156d79", "#c36a2d", "#795aa6", "#6b7e33"]


def entropy_figure():
    data = json.loads((ROOT / "results/entropy_checks.json").read_text())
    fig, ax = plt.subplots(figsize=(7.5, 3.65), constrained_layout=True)
    xs = np.linspace(-3.5, 3.5, 300)
    ax.plot(xs, ndtr(-xs), color="#202b34", lw=1.8, label=r"Limit $\Phi(-z)$")
    for color, exponent in zip(COLORS, [3, 6, 9, 12]):
        rows = [x for x in data["shannon_window"] if x["n"] == 10**exponent]
        ax.plot([float(x["actual_standardized_offset"]) for x in rows],
                [float(x["eta"]) for x in rows], "o--", color=color, ms=4,
                lw=1, label=rf"$n=10^{{{exponent}}}$")
    ax.set(xlabel=r"$z=(tH-\log n)/\sqrt{tV}$ at integer rounds",
           ylabel=r"Worst-case retained fraction $\eta_n(t)$", ylim=(-.025, 1.025))
    ax.grid(alpha=.17)
    ax.legend(ncol=3, loc="upper right", fontsize=9)
    fig.savefig(FIG / "entropy_profiles.pdf")
    fig.savefig(FIG / "entropy_profiles.png", dpi=180)
    plt.close(fig)


def phase_and_cut_figure():
    fig, axes = plt.subplots(1, 2, figsize=(9.1, 3.7), constrained_layout=True)
    alphas = np.linspace(.1, 6.7, 350)
    h_tied = -log(.4)
    b_tied = h_tied - log(2)
    axes[0].plot(alphas, np.maximum(log(4), alphas), color=COLORS[0],
                 lw=2, label="Unique maximum")
    axes[0].plot(alphas, np.maximum(log(4), alphas*b_tied/h_tied),
                 color=COLORS[1], lw=2, label=r"$p=(.4,.4,.2)$")
    axes[0].plot(alphas, np.full_like(alphas, log(4)), "--", color=COLORS[2],
                 lw=1.5, label="Uniform donors")
    axes[0].axvline(log(4), color=COLORS[0], alpha=.3, lw=1)
    axes[0].set(xlabel=r"Rarity parameter $\alpha$",
                ylabel=r"$h\,[\alpha n/h-\tau(n)]$ (leading limit)",
                title="Competing real transition centers")
    axes[0].legend(fontsize=8, loc="upper left")
    axes[0].grid(alpha=.17)

    u = np.linspace(-4.5, 4.5, 250)
    axes[1].plot(u, 1/(1+np.exp(-u)), color="#202b34", lw=1.7,
                 label="Logistic limit")
    rows = []
    b = -log(.75)
    for color, n in zip(COLORS, (16, 32, 64)):
        center = 2*(n*log(2)-log(2*n))/b
        times = sorted({max(1, round(center+2*x/b)) for x in (-4,-3,-2,-1,0,1,2,3,4)})
        rr = [numerical_row(n, t, ("0.75", "0.25"), "1") for t in times]
        rows.extend(rr)
        axes[1].plot([r["t"]*b/2-n*log(2)+log(2*n) for r in rr],
                     [r["singleton_contribution_fraction"] for r in rr],
                     "o--", color=color, ms=3.5, lw=.9, label=rf"Exact $n={n}$")
    axes[1].set(xlabel=r"$u=tb/2-n\log2+\log(2n)$",
                ylabel="Fraction from the one-site cuts", ylim=(-.025,1.025),
                title=r"Cut-size transition, $p=(3/4,1/4)$")
    axes[1].legend(fontsize=8, loc="upper left")
    axes[1].grid(alpha=.17)
    (ROOT / "results/cut_profile_diagnostics.json").write_text(json.dumps(rows, indent=2)+"\n")
    fig.savefig(FIG / "entanglement_phase.pdf")
    fig.savefig(FIG / "entanglement_phase.png", dpi=180)
    plt.close(fig)


if __name__ == "__main__":
    entropy_figure()
    phase_and_cut_figure()
    print("Wrote two PDF figures, PNG previews, and 27 cut-profile diagnostic rows.")
