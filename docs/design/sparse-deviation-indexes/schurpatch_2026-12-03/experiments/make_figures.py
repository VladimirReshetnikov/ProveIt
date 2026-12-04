"""Render the paper's exact structural experiment plots (needs matplotlib)."""

import csv
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
rows = list(csv.DictReader((ROOT / "results/operation_counts.csv").open()))
rows = [{k: (v if k == "family" else int(v)) for k, v in row.items()} for row in rows]
rows = [r for r in rows if r["family"] == "overlapping"]
selected = [r for r in rows if r["n"] == 16384]
qs = [r["edge_deviations"] for r in selected]
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                     "axes.spines.top": False, "axes.spines.right": False,
                     "pdf.fonttype": 42})
fig, axes = plt.subplots(1, 2, figsize=(10.2, 3.6), constrained_layout=True)
ax = axes[0]
ax.plot(qs, [r["cov_core_reads_max"] for r in selected], "o-", color="#126782",
        label="SchurPatch: covariance")
ax.plot(qs, [r["res_core_reads_max"] for r in selected], "s-", color="#e07a32",
        label="SchurPatch: resistance")
ax.plot(qs, [r["woodbury_dense_entries_per_covariance"] for r in selected], "--",
        color="#6b7280", label="Explicit dense Woodbury: q²")
ax.set(xscale="log", yscale="log", xlabel="Current changed edges q",
       ylabel="Dense entries accessed per query", title="A. Overlapping shortcuts")
ax.set_xticks(qs, [str(q) for q in qs])
ax.grid(True, which="major", alpha=.18)
ax.legend(frameon=False, fontsize=8, loc="upper left")
ax = axes[1]
for n, color, marker in zip([256, 1024, 4096, 16384],
                           ["#126782", "#e07a32", "#557153", "#67478f"],
                           ["o", "s", "^", "x"]):
    data = [r for r in rows if r["n"] == n]
    ax.plot(qs, [r["cov_binary_steps_max"] for r in data], marker=marker,
            color=color, label=f"n = {n:,}", alpha=.85)
ax.set(xscale="log", xlabel="Current changed edges q",
       ylabel="Binary-search comparisons (sample max)", title="B. Search depends on the core")
ax.set_xticks(qs, [str(q) for q in qs])
ax.grid(True, which="major", alpha=.18)
ax.legend(frameon=False, fontsize=8)
out = ROOT / "paper/figures"
out.mkdir(parents=True, exist_ok=True)
fig.savefig(out / "operation_counts.pdf")
fig.savefig(out / "operation_counts.png", dpi=180)
print("Generated operation_counts.pdf and operation_counts.png")
