"""Create the paper's vector figures from exact data and saved work counts.

Only this optional visualization script needs matplotlib/numpy.  The data
structure, tests, and structural experiments need only the standard library.
Run from the package root: python3 src/make_figures.py
"""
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
    "axes.labelcolor": "#19384A", "text.color": "#19384A",
    "axes.titleweight": "semibold", "pdf.fonttype": 42,
    "savefig.facecolor": "white",
})

# A deliberately irregular common component.  The added piecewise trend has
# exactly four nonzero internal second differences, all at its boundaries.
n = 96
i = np.arange(n, dtype=int)
base = ((i * 47 + 19) ** 2 % 149) - 74
delta = np.where((i >= 24) & (i < 72), 2 * i - 67, 0)
other = base + delta
curvature_delta = np.zeros(n, dtype=int)
curvature_delta[2:] = delta[2:] - 2 * delta[1:-1] + delta[:-2]
marked = np.flatnonzero(curvature_delta)
assert marked.tolist() == [24, 25, 72, 73]

fig, ax = plt.subplots(3, 1, figsize=(8.2, 5.8), sharex=True,
                       gridspec_kw={"height_ratios": [1.5, 1, 1]},
                       constrained_layout=True)
ax[0].plot(i, base, color="#67838D", lw=1.05, label="Original array")
ax[0].plot(i, other, color="#006D77", lw=1.25, label="Edited array")
ax[0].set_title("Dense numerical changes, four curvature disagreements", loc="left")
ax[0].set_ylabel("Array value")
ax[0].legend(loc="upper left", ncol=2, frameon=False)
ax[1].plot(i, delta, color="#C05A31", lw=1.6, drawstyle="steps-post")
ax[1].axhline(0, color="#C8D5DA", lw=.8)
ax[1].set_ylabel("Difference")
for b in [24, 72]:
    ax[1].axvline(b, color="#C8D5DA", ls=":", lw=.8)
markerline, stemlines, baseline = ax[2].stem(marked, curvature_delta[marked], basefmt=" ")
plt.setp(stemlines, color="#006D77", linewidth=1.7)
plt.setp(markerline, color="#006D77", markersize=5)
ax[2].axhline(0, color="#C8D5DA", lw=.8)
ax[2].set_ylabel("Curvature\ndifference")
ax[2].set_xlabel("Aligned coordinate")
for a in ax:
    a.grid(axis="y", color="#E6ECEF", lw=.6)
    a.set_xlim(0, n - 1)
fig.savefig(OUT / "curvature_example.pdf")
fig.savefig(OUT / "curvature_example.png", dpi=180)
plt.close(fig)

with (ROOT / "results/work_counts.csv").open(newline="") as stream:
    rows = list(csv.DictReader(stream))

fig, ax = plt.subplots(1, 2, figsize=(8.2, 3.5), constrained_layout=True)
styles = [
    ("independent_affine_rebuild", "Affine drift: k = 0", "#006D77", "o"),
    ("one_affine_interval", "One edited interval: k = 4", "#C05A31", "s"),
    ("min_one_trend_crossing", "Minimum with one crossing", "#6B5A96", "^"),
]
for op, label, color, marker in styles:
    selected = [r for r in rows if r["operation"] == op]
    ax[0].plot([int(r["n"]) for r in selected],
               [int(r["node_visits"]) for r in selected],
               label=label, color=color, marker=marker, lw=1.5)
ns = sorted(set(int(r["n"]) for r in rows))
ax[0].plot(ns, [2 * n for n in ns], label="Full scan: 2n input reads",
           color="#87939A", ls="--", lw=1.3)
ax[0].set_xscale("log", base=2)
ax[0].set_yscale("log", base=10)
ax[0].set_title("Comparison and selection", loc="left")
ax[0].set_ylabel("Structural count (log scale)")
ax[0].legend(fontsize=7.5, frameon=False, loc="upper left")

for switches, color, marker in [(4,"#006D77","o"),(16,"#C05A31","s"),(64,"#6B5A96","^")]:
    selected = [r for r in rows if r["operation"] == f"batch_select_{switches}_switches"]
    ax[1].plot([int(r["n"]) for r in selected],
               [int(r["node_visits"]) for r in selected],
               label=f"{switches} source switches", color=color, marker=marker, lw=1.5)
ax[1].set_xscale("log", base=2)
ax[1].set_yscale("log", base=10)
ax[1].set_title("Batch source selection", loc="left")
ax[1].set_ylabel("Inspected source nodes")
ax[1].legend(fontsize=8, frameon=False, loc="upper left")
for a in ax:
    a.set_xlabel("Array length n")
    a.set_xticks(ns, ["1,024", "4,096", "16,384", "65,536"])
    a.tick_params(axis="x", labelsize=8)
    a.grid(axis="y", color="#E6ECEF", lw=.6)
fig.savefig(OUT / "work_counts.pdf")
fig.savefig(OUT / "work_counts.png", dpi=180)
plt.close(fig)
print("Created four figure files in figures/.")
