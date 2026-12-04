#!/usr/bin/env python3
"""Plot the exact counter observations; no elapsed-time or speedup claims."""
import argparse
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--results", type=Path, default=Path("results"))
    parser.add_argument("--output", type=Path, default=Path("paper/figures"))
    args = parser.parse_args()
    rows = json.loads((args.results / "operation_counts.json").read_text())["rows"]
    args.output.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                         "axes.spines.top": False, "axes.spines.right": False,
                         "pdf.fonttype": 42})
    fig, axes = plt.subplots(1, 3, figsize=(14, 4.4))
    color, accent = "#155E75", "#C26D27"
    ax = axes[0]
    data = [r for r in rows if r["scenario"] == "single_bit_member_replacement"]
    ax.plot([r["word_count"] for r in data], [r["edit_visits"] for r in data],
            "o-", color=color, label="Measured: DAG nodes visited")
    ax.plot([r["word_count"] for r in data], [r["modeled_flat_scan_words"] for r in data],
            "s--", color=accent, label="Model: flat words scanned")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log", base=2)
    ax.set_xlabel("64-bit words per member, M")
    ax.set_ylabel("Primitive count (not elapsed time)")
    ax.set_title("One-bit member replacement\n256-member set")
    ax.legend(loc="upper left", fontsize=8)
    ax.text(.97, .05, "Zero raw-word reads during edit", transform=ax.transAxes,
            ha="right", va="bottom", fontsize=8, color=color)

    ax = axes[1]
    data = [r for r in rows if r["scenario"] == "sparse_word_batch"]
    ax.plot([r["changed_words"] for r in data], [r["edit_visits"] for r in data],
            "o-", color=color, label="Measured: DAG nodes visited")
    ax.plot([r["changed_words"] for r in data], [r["scale_reference"] for r in data],
            "--", color=accent, label=r"Reference: $t(1+\log_2(M/t))$")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log", base=2)
    ax.set_xlabel("Changed word positions, t")
    ax.set_ylabel("Nodes / reference expression")
    ax.set_title("Batch edits at spaced positions\nM = 65,536 words")
    ax.legend(loc="upper left", fontsize=8)

    ax = axes[2]
    for n, style, c in [(1024, "o-", "#83B2BF"), (4096, "s-", "#36869B"),
                        (16384, "^-", "#155E75")]:
        data = [r for r in rows if r["scenario"] == "nearby_sets" and
                r["operation"] == "union" and r["n"] == n]
        ax.plot([r["delta"] for r in data], [r["structural_calls"] for r in data],
                style, color=c, label=f"n = {n:,}")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log", base=2)
    ax.set_xlabel(r"Symmetric difference size, $\delta$")
    ax.set_ylabel("Combine + split + join calls")
    ax.set_title("Union of nearby sets\nFresh arena per measurement")
    ax.legend(loc="upper left", fontsize=8)
    for ax in axes:
        ax.grid(True, alpha=.18)
    fig.tight_layout(rect=(0, .05, 1, 1))
    fig.text(.5, .015,
             "Fixed seeds. Left-panel flat-scan curve is an explicit model, not a measured library. "
             "Theoretical bounds are proved separately.",
             ha="center", fontsize=8, color="#444444")
    fig.savefig(args.output / "operation_counts.pdf", bbox_inches="tight")
    fig.savefig(args.output / "operation_counts.png", dpi=180, bbox_inches="tight")
    plt.close(fig)
    # Compact paper figure. The first panel compares shapes of two explicitly
    # different primitive counts; the second separates work from allocation.
    fig, axes = plt.subplots(1, 2, figsize=(7.2, 3.3))
    for ax in axes:
        ax.tick_params(labelsize=7)
        ax.grid(True, alpha=.18)
    data = [r for r in rows if r["scenario"] == "single_bit_member_replacement"]
    ax = axes[0]
    ax.plot([r["word_count"] for r in data], [r["edit_visits"] for r in data],
            "o-", color=color, markersize=4, label="Measured DAG-node visits")
    ax.plot([r["word_count"] for r in data], [r["modeled_flat_scan_words"] for r in data],
            "s--", color=accent, markersize=4, label="Modeled flat-word scan")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log", base=2)
    ax.set_xlabel("Words per member, M", fontsize=8)
    ax.set_ylabel("Count (different primitive units)", fontsize=8)
    ax.set_title("One-bit member replacement", fontsize=9)
    ax.legend(loc="upper left", fontsize=6.6)
    data = [r for r in rows if r["scenario"] == "sparse_word_batch"]
    ax = axes[1]
    ax.plot([r["changed_words"] for r in data], [r["edit_visits"] for r in data],
            "o-", color=color, markersize=4, label="Measured node visits")
    ax.plot([r["changed_words"] for r in data], [r["new_blocks"] for r in data],
            "s-", color="#84634C", markersize=4, label="Measured new blocks")
    ax.plot([r["changed_words"] for r in data], [r["scale_reference"] for r in data],
            "--", color=accent, label=r"Reference $t(1+\log_2(M/t))$")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log", base=2)
    ax.set_xlabel("Changed words, t (M = 65,536)", fontsize=8)
    ax.set_ylabel("Node / block count", fontsize=8)
    ax.set_title("Work versus output sharing", fontsize=9)
    ax.legend(loc="upper left", fontsize=6.6)
    fig.tight_layout(rect=(0, .04, 1, 1))
    fig.text(.5, .01, "Operation counts, not timings. The flat scan is an analytic model, not a measured competitor.",
             ha="center", fontsize=6.5, color="#444444")
    fig.savefig(args.output / "payload_scaling.pdf", bbox_inches="tight")
    fig.savefig(args.output / "payload_scaling.png", dpi=200, bbox_inches="tight")
    plt.close(fig)
    print(json.dumps({"status": "created", "figure": str(args.output / "operation_counts.pdf")}))


if __name__ == "__main__":
    main()
