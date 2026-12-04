"""Deterministic structural scaling measurements; not a timing competition."""
from __future__ import annotations

import argparse
import csv
import gc
import json
import math
from pathlib import Path
import time

from residual_rope import Action, Arena, MARK

ROOT = Path(__file__).resolve().parents[1]


def measure(power):
    n = 2 ** power
    # Exactly 16 tokens survive the outside filter, regardless of source size.
    flat = [MARK] + ["hidden"] * (n - 18) + [MARK] + list(range(16))
    arena = Arena()
    source = arena.from_tokens(flat)
    arena.stats.reset()
    selected = source.transform(Action.O)
    filter_stats = arena.stats.snapshot()
    assert selected.to_list() == list(range(16))
    assert filter_stats["transform_calls"] == 1
    assert all(value == 0 for key, value in filter_stats.items() if key != "transform_calls")
    arena.stats.reset()
    flipped = source.insert(0, (MARK,))
    flip_stats = arena.stats.snapshot()
    assert flipped.transform(Action.O).length == n - 18
    arena.stats.reset()
    assert selected.get(15) == 15
    lookup = arena.stats.snapshot()
    arena.stats.reset()
    edited = selected.insert(8, (MARK,))
    edit_stats = arena.stats.snapshot()
    assert edited.length == 17
    assert edited.transform(Action.O).to_list() == list(range(8))
    assert edited.transform(Action.H).to_list() == list(range(8, 16))
    reach = selected.reachable_counts()
    return {
        "source_length": n,
        "source_height": source.height,
        "output_length": selected.length,
        "output_height": selected.height,
        "flat_filter_token_visits": n,
        "transform_pointer_lookups": filter_stats["transform_calls"],
        "transform_rope_allocations": filter_stats["node_allocations"],
        "transform_control_allocations": filter_stats["control_records"],
        "source_marker_insert_nodes": flip_stats["node_allocations"],
        "source_marker_insert_summary_entries": flip_stats["summary_entries"],
        "source_marker_insert_control_edges": flip_stats["control_edges"],
        "output_get_node_visits": lookup["get_steps"],
        "output_insert_nodes": edit_stats["node_allocations"],
        "output_insert_summary_entries": edit_stats["summary_entries"],
        "output_reachable_plain_nodes": reach["plain_nodes"],
        "output_reachable_control_records": reach["control_records"],
    }


def make_plot(rows):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.ticker import FuncFormatter
    plt.rcParams.update({"font.size": 10, "axes.spines.top": False,
                         "axes.spines.right": False, "figure.dpi": 160,
                         "savefig.bbox": "tight"})
    n = [r["source_length"] for r in rows]
    fig, axes = plt.subplots(2, 1, figsize=(7.0, 5.8), layout="constrained")
    ax = axes[0]
    ax.plot(n, n, marker="o", color="#586881", label="Scan: input-token visits")
    ax.plot(n, [1] * len(n), marker="s", color="#057c8c", label="Filter: control-pointer lookups")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log", base=2)
    ax.set_xlabel("Input length before filtering")
    ax.set_ylabel("Count of the stated operation")
    ax.set_title("Global filtering")
    ax.legend(frameon=False, loc="upper left", fontsize=9)
    ax.grid(alpha=.15, which="major")
    ax = axes[1]
    ax.plot(n, [r["output_insert_nodes"] for r in rows], marker="o", color="#057c8c",
            label="Insert into output: new rope nodes")
    ax.plot(n, [r["output_get_node_visits"] for r in rows], marker="s", color="#b66030",
            label="Index output: visited rope nodes")
    ax.set_xscale("log", base=2)
    ax.set_ylim(0, max(r["output_insert_nodes"] for r in rows) * 1.22)
    ax.set_xlabel("Input length before filtering")
    ax.set_ylabel("Count of the stated operation")
    ax.set_title("Editing the 16-token output")
    ax.legend(frameon=False, fontsize=9)
    ax.grid(alpha=.15)
    for ax in axes:
        ax.xaxis.set_major_formatter(FuncFormatter(lambda x, _: f"$2^{{{int(math.log2(x))}}}$" if x > 0 else ""))
    (ROOT / "figures").mkdir(exist_ok=True)
    fig.savefig(ROOT / "figures" / "structural_scaling.pdf")
    fig.savefig(ROOT / "figures" / "structural_scaling.png")
    plt.close(fig)


def tables(rows):
    lines = [r"\begin{tabular}{rrrrrr}", r"\toprule",
             r"Source $n$ & Filter nodes & Marker-edit nodes & Output $m$ & Output get & Output edit \\",
             r"\midrule"]
    for r in rows:
        lines.append(" & ".join(str(r[k]) for k in (
            "source_length", "transform_rope_allocations", "source_marker_insert_nodes",
            "output_length", "output_get_node_visits", "output_insert_nodes")) + r" \\")
    lines += [r"\bottomrule", r"\end{tabular}"]
    (ROOT / "paper" / "scaling_table.tex").write_text("\n".join(lines) + "\n")
    verification = ROOT / "results" / "verification.json"
    if verification.exists():
        v = json.loads(verification.read_text())
        table = [r"\begin{tabular}{lr}", r"\toprule", r"Check & Cases or count \\", r"\midrule",
                 f"All words of length at most 6 & {v['exhaustive']['words']}" + r" \\",
                 f"Action composition checks & {v['exhaustive']['composition_checks']}" + r" \\",
                 f"Every-position source splits & {v['exhaustive']['split_checks']}" + r" \\",
                 f"Random branching operations & {v['branching']['operations']}" + r" \\",
                 f"Additional historical checks & {v['branching']['historical_checks']}" + r" \\",
                 f"Three-mode suffix-image checks & {v['family_extension']['suffix_image_checks']}" + r" \\",
                 f"Erased payload weak references collected & {v['erasure_and_lifetimes']['hidden_payloads_collected']}" + r" \\",
                 r"Shared-DAG logical length & $2^{80}$ \\", r"\bottomrule", r"\end{tabular}"]
        (ROOT / "paper" / "validation_table.tex").write_text("\n".join(table) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-power", type=int, default=16)
    parser.add_argument("--no-plot", action="store_true")
    args = parser.parse_args()
    if not 8 <= args.max_power <= 22:
        parser.error("--max-power must lie from 8 through 22 (larger values use substantial memory)")
    start = time.perf_counter()
    rows = []
    for power in range(8, args.max_power + 1, 2):
        rows.append(measure(power))
        gc.collect()
        print(json.dumps(rows[-1]), flush=True)
    (ROOT / "results").mkdir(exist_ok=True)
    with (ROOT / "results" / "scaling.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    report = {"method": "deterministic named operation counters, not elapsed-time comparison",
              "input": "one hidden block between markers, followed by 16 surviving payloads",
              "rows": rows, "elapsed_seconds": round(time.perf_counter() - start, 3)}
    (ROOT / "results" / "scaling.json").write_text(json.dumps(report, indent=2) + "\n")
    tables(rows)
    if not args.no_plot:
        make_plot(rows)


if __name__ == "__main__":
    main()
