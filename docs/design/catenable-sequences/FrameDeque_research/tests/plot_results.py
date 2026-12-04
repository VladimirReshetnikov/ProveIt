"""Render exact structural-probe results; no timing or competitor data."""
from pathlib import Path
import json

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
data = json.loads((ROOT / "results/operation_counts.json").read_text())
rows = data["rows"]
build = [r for r in rows if r["probe"] == "build_and_front_drain"]
join = [r for r in rows if r["probe"] == "retained_deep_operand_concat"]
if not join:
    names = sorted(set(r["probe"] for r in rows))
    raise ValueError(f"Unexpected probe names: {names}")

plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 9,
                     "axes.spines.top": False, "axes.spines.right": False,
                     "pdf.fonttype": 42})
fig, axes = plt.subplots(1, 2, figsize=(9.1, 3.1), constrained_layout=True)
ax = axes[0]
ax.plot([r["n"] for r in build],
        [r["structural_steps_per_public_call"] for r in build],
        color="#167d8d", marker="o", linewidth=2)
ax.set_title("Complete construction and drain", loc="left", weight="bold")
ax.set_ylabel("Structural steps / public call")
ax.set_ylim(0, 4.2)
ax.set_xlabel("Elements inserted, then removed")

ax = axes[1]
for field, label, color, marker in [
    ("raw_allocations", "Raw shape records", "#17324d", "o"),
    ("thunks_created", "New structural suspensions", "#167d8d", "s"),
]:
    ax.plot([r["n"] for r in join],
            [r[field] / r["public_calls"] for r in join],
            color=color, marker=marker, linewidth=2, label=label)
ax.set_title("Repeated joins of retained operands", loc="left", weight="bold")
ax.set_ylabel("Allocations / catenation")
ax.set_xlabel("Length of each operand (one warmup excluded)")
ax.set_ylim(0, 7.2)
ax.legend(loc="center right", frameon=False, fontsize=8)
for ax in axes:
    ax.set_xscale("log", base=2)
    ax.set_xticks([64, 128, 256, 512, 1024, 2048])
    ax.set_xticklabels(["64", "128", "256", "512", "1,024", "2,048"])
    ax.grid(axis="y", color="#dbe3eb", linewidth=.7)
    ax.set_axisbelow(True)
fig.savefig(ROOT / "paper/operation_counts.pdf", bbox_inches="tight")
fig.savefig(ROOT / "paper/operation_counts.png", dpi=170, bbox_inches="tight")
print("Rendered paper/operation_counts.pdf and .png")
