#!/usr/bin/env python3
"""Create the manuscript's exact two-panel holonomy figure.

No sampled minimum is used: the phase minimum is the analytic expression
given in phase_minimum(). The curves evaluate the proved formulas directly.
Run: python3 code/make_figures.py
Requires NumPy and Matplotlib.
"""

from __future__ import annotations

import math
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def distance_to_integer(x):
    return abs(x - np.floor(x + 0.5))


def filling_energy(nu: float, t):
    t = np.asarray(t) % 1
    if nu <= 1:
        return nu * t * (1 - t)
    whole = math.floor(nu)

    def branch(width):
        return nu * (width**2 / 4 - distance_to_integer(t + width / 2)**2) - (width**3 - width) / 6

    return np.maximum(branch(whole), branch(whole + 1))


def phase_minimum(nu: float) -> float:
    whole = math.floor(nu)
    fraction = nu - whole
    return whole * (whole**2 - 1) / 12 + whole * fraction * (whole + 1)**2 / (4 * nu)


def main() -> None:
    destination = Path(__file__).resolve().parents[1] / "figures"
    destination.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 10,
        "axes.labelsize": 10.5,
        "axes.titlesize": 10.5,
        "xtick.labelsize": 9,
        "ytick.labelsize": 9,
        "legend.fontsize": 8.8,
        "mathtext.fontset": "stix",
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.edgecolor": "#667085",
        "axes.labelcolor": "#182230",
        "text.color": "#182230",
        "xtick.color": "#344054",
        "ytick.color": "#344054",
    })
    figure, axes = plt.subplots(1, 2, figsize=(8.4, 3.65), layout="constrained")
    t = np.linspace(0, 1, 2401)
    colors = ["#0891B2", "#2563EB", "#9333EA", "#D97706", "#B91C1C"]
    linestyles = ["--", "-", "-.", "-", "-"]
    for nu, color, linestyle in zip([0.6, 1.0, 1.5, 2.0, 3.0], colors, linestyles):
        y = filling_energy(nu, t) - phase_minimum(nu)
        assert float(y.min()) >= -1e-12
        axes[0].plot(t, y, color=color, linewidth=1.8, linestyle=linestyle, label=rf"$\nu={nu:g}$")
    axes[0].set_title("(a) Filling changes the preferred phase", loc="left", pad=10)
    axes[0].set_xlabel(r"Holonomy phase $t=\theta/(2\pi)$")
    axes[0].set_ylabel(r"$e_\nu(t)-\min_u e_\nu(u)$")
    axes[0].set_xlim(0, 1)
    axes[0].set_ylim(-0.025, 0.82)
    axes[0].set_xticks([0, 0.25, 0.5, 0.75, 1], ["0", r"$1/4$", r"$1/2$", r"$3/4$", "1"])
    axes[0].set_yticks([0, 0.25, 0.5, 0.75])
    axes[0].legend(loc="upper left", ncol=2, framealpha=0.94, facecolor="white", edgecolor="#D0D5DD", handlelength=1.5, columnspacing=1.0)

    epsilon = np.linspace(0, 0.99, 1601)
    s = np.sqrt(1 - epsilon**2)
    for theta, label, color in [
        (0.0, r"$\theta=0$", "#2563EB"),
        (math.pi / 2, r"$\theta=\pi/2$", "#D97706"),
        (math.pi, r"$\theta=\pi$", "#9333EA"),
    ]:
        residual = math.pi**2 * (1 - s) + s * theta * (2 * math.pi - theta)
        axes[1].plot(epsilon, residual, linewidth=2.0, color=color, label=label)
    axes[1].set_title(r"(b) Varying density, $\nu=L=m=1$", loc="left", pad=10)
    axes[1].set_xlabel(r"Density modulation $\varepsilon$")
    axes[1].set_ylabel("Residual kinetic energy")
    axes[1].set_xlim(0, 1)
    axes[1].set_ylim(-0.3, 10.55)
    axes[1].set_xticks([0, 0.25, 0.5, 0.75, 1], ["0", ".25", ".5", ".75", "1"])
    axes[1].set_yticks([0, math.pi**2 / 4, math.pi**2 / 2, 3 * math.pi**2 / 4, math.pi**2],
                     ["0", r"$\pi^2/4$", r"$\pi^2/2$", r"$3\pi^2/4$", r"$\pi^2$"])
    axes[1].legend(loc="lower left", framealpha=0.94, facecolor="white", edgecolor="#D0D5DD")
    for axis in axes:
        axis.grid(True, color="#EAECF0", linewidth=0.7)
        axis.set_axisbelow(True)
    figure.savefig(destination / "holonomy_filling.pdf", metadata={"Title": "Exact holonomy filling and density-profile laws", "Author": "AI-assisted research for Vladimir Reshetnikov"})
    figure.savefig(destination / "holonomy_filling.png", dpi=220)
    plt.close(figure)
    print(destination / "holonomy_filling.pdf")
    print(destination / "holonomy_filling.png")


if __name__ == "__main__":
    main()
