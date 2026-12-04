#!/usr/bin/env python3
"""Plot recorded BoundaryPatch operation counts, without timing claims."""
from __future__ import annotations

import argparse
import csv
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker as mticker


ROOT = Path(__file__).resolve().parents[1]
LABELS = {
    "interior_paint_0": "Interior paint",
    "aligned_copy_0_into_1": "Aligned copy",
    "interior_restore_after_paint_0": "Interior restoration",
}
COLORS = {"interior_paint_0": "#177E89", "aligned_copy_0_into_1": "#204A87", "interior_restore_after_paint_0": "#C65D21"}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=ROOT / "results" / "scaling.csv")
    parser.add_argument("--output-dir", type=Path, default=ROOT / "figures")
    args = parser.parse_args()
    with args.input.open(newline="", encoding="utf-8") as stream:
        rows = list(csv.DictReader(stream))
    for r in rows:
        for key in r.keys() - {"workload"}:
            r[key] = int(r[key])
    plt.rcParams.update({
        "font.family": "DejaVu Sans", "font.size": 10,
        "axes.titlesize": 12, "axes.labelsize": 10,
        "axes.spines.top": False, "axes.spines.right": False,
        "pdf.fonttype": 42, "ps.fonttype": 42,
    })
    fig, axes = plt.subplots(1, 2, figsize=(11.2, 4.1), constrained_layout=True)
    left, right = axes
    for workload, label in LABELS.items():
        group = [r for r in rows if r["workload"] == workload]
        left.plot([r["log2_n"] for r in group],
                  [r["mask_allocations"] + r["value_allocations"] for r in group],
                  marker="o", markersize=3.7, linewidth=1.8,
                  color=COLORS[workload], label=label)
    left.set(title="A. New tree nodes per interior edit", xlabel=r"Array length $n = 2^k$ (horizontal axis: $k$)", ylabel="AVL mask nodes + Mixed value nodes")
    left.xaxis.set_major_locator(mticker.MaxNLocator(integer=True))
    left.set_ylim(bottom=0)
    left.grid(axis="y", alpha=.22)
    left.legend(frameon=False, loc="upper left", fontsize=9)

    group = [r for r in rows if r["workload"] == "whole_paint_0"]
    assert all(r["mask_allocations"] == 0 and r["value_allocations"] == 0 and r["shares_prepared_template_root"] == 1 for r in group)
    right.plot([r["log2_n"] for r in group], [r["boundary_count"] for r in group],
               marker="s", markersize=4, linewidth=1.9, color="#204A87")
    right.set_yscale("log", base=2)
    right.set(title="B. Dense mismatch mask reused by whole paint", xlabel=r"Array length $n = 2^k$ (horizontal axis: $k$)", ylabel="Boundaries in the shared template")
    right.xaxis.set_major_locator(mticker.MaxNLocator(integer=True))
    right.yaxis.set_major_locator(mticker.LogLocator(base=2, numticks=6))
    right.yaxis.set_major_formatter(mticker.LogFormatterMathtext(base=2))
    right.grid(axis="y", alpha=.22)
    last = group[-1]
    right.text(.04, .94,
               "Every point: 0 new tree nodes\n"
               "Prepared template reused by identity\n"
               f"Largest case: {last['boundary_count']:,} boundaries",
               transform=right.transAxes, va="top", ha="left", fontsize=9.1,
               bbox={"boxstyle": "round,pad=.5", "facecolor": "#EDF5F4", "edgecolor": "none"})
    args.output_dir.mkdir(parents=True, exist_ok=True)
    for suffix in ("pdf", "png"):
        fig.savefig(args.output_dir / f"scaling.{suffix}", dpi=190, facecolor="white")
    print(f"Plotted actual records from {args.input}")
    print(f"Saved {args.output_dir / 'scaling.pdf'} and {args.output_dir / 'scaling.png'}")


if __name__ == "__main__":
    main()
