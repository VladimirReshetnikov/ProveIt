#!/usr/bin/env python3
"""Plot the proved limiting exponent formulas; these are not timing data."""
from pathlib import Path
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
    "axes.labelcolor": "#20364b", "text.color": "#20364b",
    "xtick.color": "#475569", "ytick.color": "#475569",
    "axes.edgecolor": "#cbd5e1", "pdf.fonttype": 42,
})
fig, axes = plt.subplots(1, 2, figsize=(7.4, 3.4), constrained_layout=True)
a = np.linspace(0, 6, 501)
axes[0].plot(a, np.maximum(0.5, a/4), color="#00727d", linewidth=2.8)
axes[0].axvline(2, color="#c06d35", linestyle="--", linewidth=1.2)
axes[0].scatter([2], [0.5], color="#c06d35", zorder=5, s=30)
axes[0].annotate("transition at a = 2", (2, 0.5), xytext=(2.55, 0.34),
                 fontsize=9, arrowprops={"arrowstyle": "-", "color": "#c06d35"})
axes[0].set(xlabel=r"$a = \lim r/\log_2 n$",
            ylabel=r"exponent of $n$ in $L(B)/2^n$",
            xlim=(0, 6), ylim=(0.2, 1.6))
axes[0].set_title("Logarithmic scale", loc="left", fontweight="bold", pad=12)
axes[0].grid(axis="y", color="#e2e8f0", linewidth=0.65)
rho = np.linspace(0, 0.5, 200)
axes[1].plot(rho, 1+rho/4, color="#142e4b", linewidth=2.8)
axes[1].scatter([0, .5], [1, 9/8], color="#142e4b", s=24, zorder=5)
axes[1].set(xlabel=r"$\rho = \lim r/n$",
            ylabel=r"exponent of $N=2^n$ in $L(B)$",
            xlim=(-.015, .515), ylim=(.99, 1.14))
axes[1].set_yticks([1, 1.025, 1.05, 1.075, 1.1, 1.125],
                  ["1", "1.025", "1.05", "1.075", "1.10", "9/8"])
axes[1].set_title("Polynomial scale", loc="left", fontweight="bold", pad=12)
axes[1].grid(axis="y", color="#e2e8f0", linewidth=0.65)
fig.savefig(OUT / "phase_diagram.pdf", bbox_inches="tight")
fig.savefig(OUT / "phase_diagram.png", dpi=180, bbox_inches="tight")
print("Created phase_diagram.pdf and phase_diagram.png")
