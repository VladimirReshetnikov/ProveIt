#!/usr/bin/env python3
"""Create publication figures for the proved formulas, not experimental data."""
from pathlib import Path
import csv
import math

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
FIG = ROOT / "figures"
FIG.mkdir(exist_ok=True)
plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 10,
    "axes.spines.top": False, "axes.spines.right": False,
    "axes.labelcolor": "#27354a", "text.color": "#27354a",
    "xtick.color": "#4b5563", "ytick.color": "#4b5563",
    "axes.edgecolor": "#b0b8c2", "pdf.fonttype": 42,
})

q = np.linspace(0, 9/8, 501)
frontier = 1 + 4*q*q/(9*(9-4*q))
baseline = np.maximum(1, q)
fig, ax = plt.subplots(figsize=(7.6, 4.2), constrained_layout=True)
ax.fill_between(q, baseline, frontier, color="#d8ecec")
ax.plot(q, frontier, color="#126c74", linewidth=2.7, label=r"Sharp frontier $\Psi(q)$")
ax.plot(q, baseline, color="#667080", linestyle="--", linewidth=1.5,
        label=r"Dimension / quotient baseline $\max(1,q)$")
ax.scatter([1], [49/45], s=44, zorder=4, color="#b56728")
ax.annotate(r"$q=1,\quad \Psi(1)=49/45$",
            xy=(1, 49/45), xytext=(.43, 1.104),
            arrowprops={"arrowstyle": "-", "color": "#b56728"},
            color="#8b4d1c", fontsize=11)
ax.set(xlim=(0, 1.15), ylim=(.995, 1.14),
       xlabel=r"Quotient exponent $q=\log_D Q$",
       ylabel="Worst-case arithmetic exponent in dimension D")
ax.set_xticks([0, .25, .5, .75, 1, 9/8])
ax.set_xticklabels(["0", "1/4", "1/2", "3/4", "1", "9/8"])
ax.grid(axis="y", color="#e5e9ee", linewidth=.7)
ax.legend(loc="upper left", frameon=False, fontsize=9)
fig.savefig(FIG / "frontier.pdf")
fig.savefig(FIG / "frontier.png", dpi=190)
plt.close(fig)
with (FIG / "frontier.csv").open("w", newline="") as stream:
    writer = csv.writer(stream)
    writer.writerow(["q", "Psi_q", "baseline"])
    writer.writerows(zip(q, frontier, baseline))

L = 400
centers = np.linspace(.25, .5, 6)
t = np.linspace(0, .75, 1501)
values = [np.exp(-L/(1+u)**2*(t-u)**2) for u in centers]
fig, ax = plt.subplots(figsize=(7.6, 3.6), constrained_layout=True)
for u, v in zip(centers, values):
    ax.plot(t, v, color="#78a9ae", linewidth=1.0)
ax.plot(t, np.sum(values, axis=0), color="#243e63", linewidth=2.5,
        label="One common price: sum of profiles")
ax.axhline(len(centers), linestyle="--", color="#b56728", linewidth=1.3,
           label="Sum of separately optimized prices")
ax.set(xlim=(.10, .67), ylim=(0, 6.6), xlabel="Spectral parameter t",
       ylabel=r"Evaluation divided by $e^L$")
ax.legend(loc="upper left", frameon=False, fontsize=9)
ax.grid(axis="y", color="#e5e9ee", linewidth=.7)
fig.savefig(FIG / "batch_profiles.pdf")
fig.savefig(FIG / "batch_profiles.png", dpi=190)
plt.close(fig)
