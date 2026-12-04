#!/usr/bin/env python3
"""Create the paper's vector figures from the saved probe results."""

from pathlib import Path
import json
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import MaxNLocator

ROOT = Path(__file__).resolve().parents[1]
FIG = ROOT / "paper" / "figures"
FIG.mkdir(parents=True, exist_ok=True)
data = json.loads((ROOT / "results" / "probes.json").read_text())
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                     "axes.spines.top": False, "axes.spines.right": False,
                     "axes.labelcolor": "#233746", "text.color": "#233746",
                     "axes.edgecolor": "#8f9ca6", "savefig.bbox": "tight",
                     "pdf.fonttype": 42})
ink, teal, rust = "#233746", "#087e8b", "#bf563a"

fig, axes = plt.subplots(1, 2, figsize=(10.4, 3.65), constrained_layout=True)
rows = data["stable"]
xs = [r["n"] for r in rows]
axes[0].loglog(xs, [r["scalar_entries_touched"] for r in rows],
              "s--", color=rust, label="Explicit cohort entries")
axes[0].loglog(xs, [r["visits"] for r in rows], "o-", color=teal,
              label="CohortCut node visits")
axes[0].set(xlabel="Universe size n", ylabel="Entries / tree nodes visited",
            title="Large cohort, zero membership changes")
axes[0].grid(True, which="major", alpha=.16)
axes[0].legend(frameon=False, fontsize=8, loc="upper left")
rows = [r for r in data["recourse"] if r["replacements"] > 0]
xs = [r["replacements"] for r in rows]
axes[1].loglog(xs, [r["visits"] for r in rows], "o-", color=teal,
              label="Node visits")
axes[1].loglog(xs, [r["allocations"] for r in rows], "s--", color=rust,
              label="Node allocations")
axes[1].set(xlabel="Actual replacements K", ylabel="Structural work",
            title="Same 8,192-record cohort; varying K")
axes[1].grid(True, which="major", alpha=.16)
axes[1].legend(frameon=False, fontsize=8)
fig.savefig(FIG / "structural_work.pdf")
fig.savefig(FIG / "structural_work.png", dpi=180)
plt.close(fig)

# Exact deterministic illustration: scaling a cohort changes only two IDs.
before = [1, 9, 2, 10, 3, 11, 4, 12]
after = before.copy()
for i in range(1, 6):
    after[i] /= 4
k = 4
old = set(sorted(range(8), key=lambda i: (before[i], i))[:k])
new = set(sorted(range(8), key=lambda i: (after[i], i))[:k])
fig, axes = plt.subplots(1, 2, figsize=(10.4, 3.1), sharey=True,
                         constrained_layout=True)
for ax, values, sample, title in zip(axes, [before, after], [old, new],
                                    ["Before cohort scaling", "After scores / 4 on IDs 1–5"]):
    ax.axvspan(.5, 5.5, color=teal, alpha=.065)
    for i, p in enumerate(values):
        ax.vlines(i, 0, p, color="#d6dfe3", linewidth=2)
        ax.scatter(i, p, color=teal if i in sample else "#9aa7b0",
                   marker="o" if i in sample else "x", s=55, zorder=4)
    threshold = max(values[i] for i in sample)
    ax.axhline(threshold, color=rust, linestyle="--", linewidth=1)
    ax.set(xlabel="Stable item ID", title=title)
    ax.xaxis.set_major_locator(MaxNLocator(integer=True))
    ax.grid(axis="y", alpha=.15)
axes[0].set_ylabel("Score (smaller is selected)")
fig.savefig(FIG / "worked_example.pdf")
fig.savefig(FIG / "worked_example.png", dpi=180)
plt.close(fig)
print("Created two PDF and PNG figures.")
