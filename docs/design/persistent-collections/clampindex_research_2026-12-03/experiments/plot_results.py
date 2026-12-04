"""Render the paper's exact structural-work measurements (requires matplotlib)."""
from __future__ import annotations

import csv
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results"
with (RESULTS / "work_counts.csv").open() as fp:
    rows = list(csv.DictReader(fp))
replay = [r for r in rows if r["operation"] == "branch_global_cap"]
n = [int(r["n"]) for r in replay]
fast = [int(r["clampindex_work"])/int(r["operations"]) for r in replay]
beats = [int(r["beats_work"])/int(r["operations"]) for r in replay]

plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 9,
                     "axes.spines.top": False, "axes.spines.right": False,
                     "axes.labelcolor": "#243b53", "text.color": "#243b53",
                     "axes.titleweight": "bold", "pdf.fonttype": 42})
fig, axes = plt.subplots(1, 2, figsize=(10.2, 3.7), constrained_layout=True)
axes[0].plot(n, beats, "o-", color="#9b3f31", label="Path-copy beats")
axes[0].plot(n, fast, "o-", color="#116466", label="ClampIndex")
axes[0].set_title("A. Independent cap branches")
axes[0].set_ylabel("Structural events per cap (log scale)")
axes[0].set_yscale("log", base=2)
axes[0].legend(frameon=False, loc="upper left")
colors = ["#116466", "#d99c24", "#7366a5", "#4979a5"]
labels = [("point_set_after_clip", "Point assignment"),
          ("range_quantile_after_clip", "Range quantile"),
          ("range_sum_after_clip", "Range sum"),
          ("range_count_after_clip", "Range count")]
for color, (name, label) in zip(colors, labels):
    selected = [r for r in rows if r["operation"] == name]
    axes[1].plot([int(r["n"]) for r in selected],
                 [int(r["clampindex_work"]) for r in selected], "o-",
                 color=color, markersize=4, label=label)
axes[1].set_title("B. Operations after a pending clip")
axes[1].set_ylabel("Structural events (log scale)")
axes[1].set_yscale("log", base=2)
axes[1].legend(frameon=False, fontsize=8, loc="upper left")
for ax in axes:
    ax.set_xscale("log", base=2)
    ax.set_xticks([64, 256, 1024, 4096, 16384, 32768])
    ax.xaxis.set_major_formatter(FuncFormatter(lambda x, _: f"{int(x):,}"))
    ax.tick_params(axis="x", labelrotation=25)
    ax.set_xlabel("Number of positions")
    ax.grid(which="major", color="#d7e0e6", linewidth=.6)
    ax.set_axisbelow(True)
fig.savefig(RESULTS / "structural_work.pdf", bbox_inches="tight")
fig.savefig(RESULTS / "structural_work.png", dpi=200, bbox_inches="tight")
plt.close(fig)
print("Created results/structural_work.pdf and results/structural_work.png")
