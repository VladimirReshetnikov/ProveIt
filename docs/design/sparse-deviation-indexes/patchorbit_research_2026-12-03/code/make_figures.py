"""Plot the measured operation counts stored in CSV; needs matplotlib."""
import csv
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
rows = list(csv.DictReader((ROOT / "results/live_support.csv").open()))
k = [int(r["k"]) for r in rows]
plt.rcParams.update({"font.size": 10, "axes.spines.top": False,
                     "axes.spines.right": False, "pdf.fonttype": 42})
fig, ax = plt.subplots(figsize=(6.8, 3.5), constrained_layout=True)
for field, label, color, marker in [
    ("rotations_per_op", "Splay rotations", "#176b73", "o"),
    ("avl_comparisons_per_op", "Ordered-set comparisons", "#bc6a22", "s"),
    ("accesses_per_op", "Link-cut access calls", "#576074", "^")
]:
    ax.plot(k, [float(r[field]) for r in rows], label=label, color=color, marker=marker)
ax.set_xscale("log", base=2)
ax.set_xticks(k, [str(x) for x in k])
ax.set_xlabel("Current changed successors k (baseline n = 8192)")
ax.set_ylabel("Count per public operation")
ax.grid(axis="y", alpha=.2)
ax.legend(frameon=False, fontsize=9)
(ROOT / "figures").mkdir(exist_ok=True)
fig.savefig(ROOT / "figures/operation_counts.pdf")
fig.savefig(ROOT / "figures/operation_counts.png", dpi=180)
print("Wrote figures/operation_counts.pdf and .png")
