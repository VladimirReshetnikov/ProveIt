"""Regenerate the paper's count plots from recorded, deterministic CSV data."""
from __future__ import annotations

import csv
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]


def main():
    with (ROOT / "results/scan_scaling.csv").open() as stream:
        scans = [{k: int(v) for k, v in row.items()} for row in csv.DictReader(stream)]
    with (ROOT / "results/history_scaling.csv").open() as stream:
        histories = [{k: int(v) for k, v in row.items()} for row in csv.DictReader(stream)]
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 9,
                         "axes.spines.top": False, "axes.spines.right": False,
                         "axes.labelcolor": "#19334a", "text.color": "#19334a"})
    fig, axes = plt.subplots(1, 3, figsize=(10.5, 3.2), constrained_layout=True)
    x = [row["n"] for row in scans]
    ax = axes[0]
    ax.plot(x, [row["scan_policy_calls"] for row in scans], color="#167d9a",
            marker="o", ms=3, label="Policy calls")
    ax.plot(x, [row["scan_nodes"] for row in scans], color="#d17b28",
            marker="s", ms=3, label="Nodes allocated")
    ax.set_xscale("log", base=2)
    ax.set_xticks([256, 4096, 65536, 1048576],
                  [r"$2^8$", r"$2^{12}$", r"$2^{16}$", r"$2^{20}$"])
    ax.set_ylim(0, 4)
    ax.set_yticks(range(5))
    ax.set(xlabel="Logical sequence length", ylabel="Count per whole scan",
           title="Whole-sequence prefix minimum")
    ax.legend(loc="center right", frameon=False, fontsize=8)
    ax = axes[1]
    for key, label, color in (("access_visits", "Indexed access", "#167d9a"),
                              ("split_visits", "Split", "#5364ab"),
                              ("range_visits", "Interval scan", "#d17b28")):
        ax.plot([row["height"] for row in scans], [row[key] for row in scans],
                color=color, marker="o", ms=3, label=label)
    ax.set(xlabel="Tree height", ylabel="Structural helper visits",
           title="Partial operations")
    ax.legend(frameon=False, fontsize=8)
    ax = axes[2]
    xs = [row["scan_history"] for row in histories if row["scan_history"]]
    rows = [row for row in histories if row["scan_history"]]
    ax.plot(xs, [row["tag_coefficients"] for row in rows],
            color="#167d9a", marker="o", ms=4, label="Tag coefficients")
    ax.plot(xs, [row["summary_coefficients"] for row in rows],
            color="#d17b28", marker="s", ms=4, label="Summary coefficients")
    ax.set_xscale("log")
    ax.set_ylim(0, 20)
    ax.set(xlabel="Number of previous scans", ylabel="Coefficient positions",
           title="Three numerical channels")
    ax.legend(frameon=False, loc="center right", fontsize=8)
    for ax in axes:
        ax.grid(alpha=0.18)
    (ROOT / "figures").mkdir(exist_ok=True)
    fig.savefig(ROOT / "figures/scaling.pdf")
    fig.savefig(ROOT / "figures/scaling.png", dpi=200)
    print("Wrote figures/scaling.pdf and figures/scaling.png")


if __name__ == "__main__":
    main()
