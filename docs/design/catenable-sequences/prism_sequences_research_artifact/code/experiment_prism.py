#!/usr/bin/env python3
"""Reproduce Prism's structural scaling illustration (not a timing benchmark).

The class alphabet has q=3 and the full projection family has r=8 roots. The
flat-list baseline actually tests every input record. It is NOT an implemented
finger-tree comparison. Tree-node visits/copies, routes, histogram cells, and
lazy-tag cells are different event types, not interchangeable machine costs.

Run test_prism.py first to produce the sparse-survivor regression results, then:
    python3 experiment_prism.py
Matplotlib is optional; without it the JSON, CSV, and LaTeX table are still made.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import sys
from pathlib import Path

from prism_core import Prism, Record, Stats


DEFAULT_SIZES = (32, 128, 512, 2048, 8192, 32768, 65536)
OPERATIONS = ("filter", "erase_merge", "middle_erase", "self_concat")


def flat_filter(records: list[Record], mask: int) -> tuple[list[Record], int]:
    output: list[Record] = []
    examined = 0
    for record in records:
        examined += 1
        if mask & (1 << record.label):
            output.append(record)
    return output, examined


def flat_map(records: list[Record], mapping: tuple[int | None, ...]) -> list[Record]:
    return [Record(mapping[r.label], r.payload) for r in records if mapping[r.label] is not None]


def check_result(result: Prism, expected: list[Record], n: int) -> None:
    assert len(result) == len(expected)
    counts = tuple(sum(record.label == label for record in expected) for label in range(3))
    assert result.histogram == counts
    # Complete comparison on small/moderate data; representative reads at every
    # larger size. These validation operations do not receive measured counters.
    if n <= 2048:
        assert result.to_list() == expected
    else:
        indices = sorted({0, len(expected) // 4, len(expected) // 2,
                          3 * len(expected) // 4, len(expected) - 1})
        for index in indices:
            assert result.at(index) == expected[index]


def run_case(n: int) -> dict:
    q, r = 3, 8
    records = [Record(i % q, i) for i in range(n)]
    source = Prism.from_records(records, q)
    source_histogram = source.histogram
    expected_filter, scanned = flat_filter(records, 0b101)
    filter_stats = Stats()
    filtered = source.filter_mask(0b101, stats=filter_stats)
    check_result(filtered, expected_filter, n)

    merge_map = (2, None, 2)
    map_stats = Stats()
    mapped = source.relabel(merge_map, stats=map_stats)
    check_result(mapped, flat_map(records, merge_map), n)

    first, end = n // 4, 3 * n // 4
    erase_map = (0, None, 2)
    range_stats = Stats()
    middle = source.range_transform(first, end, erase_map, stats=range_stats)
    wanted_middle = records[:first] + flat_map(records[first:end], erase_map) + records[end:]
    check_result(middle, wanted_middle, n)

    join_stats = Stats()
    joined = source.concat(source, stats=join_stats)
    check_result(joined, records + records, n)

    # Source remains alive throughout every measured update. Check persistence
    # independently of the output checks and outside the recorded operations.
    assert len(source) == n and source.histogram == source_histogram
    for index in sorted({0, n // 2, n - 1}):
        assert source.at(index) == records[index]
    assert filter_stats.projection_routes == r
    assert filter_stats.node_copies == filter_stats.node_visits == filter_stats.leaf_reads == 0
    assert map_stats.projection_routes == r and map_stats.node_copies == 4
    assert map_stats.node_visits == map_stats.leaf_reads == 0
    # Every nonempty projection is joined with itself, hence equal heights.
    assert join_stats.node_copies == r - 1
    assert scanned == n
    return {
        "n": n, "q": q, "projection_roots": r,
        "input_pattern": "Record(i % 3, i)",
        "flat_records_examined": scanned,
        "filter": {"keep_mask": 5, "output_length": len(filtered), "counts": filter_stats.snapshot()},
        "erase_merge": {"mapping": [2, None, 2], "output_length": len(mapped),
                         "counts": map_stats.snapshot()},
        "middle_erase": {"first": first, "end": end, "mapping": [0, None, 2],
                          "output_length": len(middle), "counts": range_stats.snapshot()},
        "self_concat": {"output_length": len(joined), "counts": join_stats.snapshot()},
        "validation": "full flat equality" if n <= 2048 else "length, histogram, representative reads",
    }


def write_csv(report: dict, destination: Path) -> None:
    fields = ["n", "q", "projection_roots", "flat_records_examined"]
    counter_names = list(report["cases"][0]["filter"]["counts"])
    fields += [operation + "_" + counter for operation in OPERATIONS for counter in counter_names]
    fields += [operation + "_output_length" for operation in OPERATIONS]
    with destination.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields)
        writer.writeheader()
        for case in report["cases"]:
            row = {field: case[field] for field in ("n", "q", "projection_roots", "flat_records_examined")}
            for operation in OPERATIONS:
                row.update({operation + "_" + counter: value
                            for counter, value in case[operation]["counts"].items()})
                row[operation + "_output_length"] = case[operation]["output_length"]
            writer.writerow(row)


def write_tex(report: dict, destination: Path) -> None:
    rows = []
    for case in report["cases"]:
        values = (case["n"], case["flat_records_examined"],
                  case["filter"]["counts"]["projection_routes"],
                  case["erase_merge"]["counts"]["node_copies"],
                  case["self_concat"]["counts"]["node_copies"],
                  case["middle_erase"]["counts"]["node_copies"])
        rows.append(" & ".join(str(value) for value in values) + r" \\")
    content = r"""% Generated by code/experiment_prism.py; structural counts, not timings.
\begin{table}[htbp]
\centering
\small
\begin{tabular}{rrrrrr}
\toprule
$n$ & Scan tests & Filter routes & Relabel nodes & Self-join nodes & Range nodes \\
\midrule
""" + "\n".join(rows) + r"""
\bottomrule
\end{tabular}
\caption{Measured structural events for $q=3$ and $r=8$ projections.
The flat scan tests every input record. Pure filtering retains classes $0,2$;
the relabeling sends $0,2$ to $2$ and erases $1$. Self-join concatenates a
sequence with itself, so corresponding projection heights agree. The range
operation erases class $1$ from $[n/4,3n/4)$. Each column counts its named event;
these are not timing ratios or an implemented finger-tree benchmark.}
\label{tab:prism-scaling}
\end{table}
"""
    destination.write_text(content, encoding="utf-8")


def write_plot(report: dict, destination: Path) -> bool:
    try:
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
        from matplotlib.ticker import FixedLocator, FuncFormatter
    except ImportError:
        return False
    cases = report["cases"]
    ns = [case["n"] for case in cases]
    scan = [case["flat_records_examined"] for case in cases]
    routes = [case["filter"]["counts"]["projection_routes"] for case in cases]
    copies = lambda operation: [case[operation]["counts"]["node_copies"] for case in cases]
    with plt.rc_context({"font.family": "DejaVu Sans", "font.size": 9,
                         "axes.spines.top": False, "axes.spines.right": False,
                         "axes.labelcolor": "#243344", "text.color": "#243344",
                         "xtick.color": "#4a5664", "ytick.color": "#4a5664",
                         "pdf.fonttype": 42}):
        fig, axes = plt.subplots(1, 2, figsize=(10.1, 3.7), gridspec_kw={"wspace": 0.28})
        ax = axes[0]
        ax.plot(ns, scan, color="#c25b37", marker="o", linewidth=1.9,
                markersize=4.5, label="Flat scan: records tested")
        ax.plot(ns, routes, color="#215b86", marker="s", linewidth=1.9,
                markersize=4.3, label="Prism filter: projection routes")
        ax.set_xscale("log", base=2)
        ax.set_yscale("log", base=2)
        ax.set_ylabel("Named structural events (log scale)")
        ax.set_title("Stable class filtering", loc="left", fontweight="bold", pad=11)
        ax.legend(frameon=False, loc="upper left", fontsize=8)
        ax.grid(axis="y", color="#e3e8ed", linewidth=0.6)
        ax.set_ylim(4, max(ns) * 2.5)
        ax = axes[1]
        ax.plot(ns, copies("self_concat"), color="#24806b", marker="o", linewidth=1.9,
                markersize=4.5, label="Self-concatenation")
        ax.plot(ns, copies("erase_merge"), color="#8262a0", marker="D", linewidth=1.9,
                markersize=4, label="Erasing relabeling")
        ax.plot(ns, copies("filter"), color="#215b86", marker="s", linewidth=1.9,
                markersize=4.3, label="Pure filter")
        ax.set_xscale("log", base=2)
        ax.set_ylim(-0.6, 9.8)
        ax.set_yticks([0, 2, 4, 6, 8])
        ax.set_ylabel("New AVL nodes")
        ax.set_title("Allocation per operation", loc="left", fontweight="bold", pad=11)
        ax.legend(frameon=False, loc="upper right", fontsize=8)
        ax.grid(axis="y", color="#e3e8ed", linewidth=0.6)
        ticks = [ns[i] for i in sorted({0, min(2, len(ns)-1), min(4, len(ns)-1), len(ns)-1})]
        for ax in axes:
            ax.set_xlabel("Current input length n")
            ax.xaxis.set_major_locator(FixedLocator(ticks))
            ax.xaxis.set_major_formatter(FuncFormatter(lambda x, pos: f"{int(x):,}"))
        fig.suptitle("Prism structural scaling  |  q = 3 classes, r = 8 projections",
                     fontsize=12, fontweight="bold", x=0.08, ha="left", y=0.99)
        fig.text(0.08, 0.015,
                 "Different event categories are shown explicitly. No throughput or finger-tree benchmark is claimed.",
                 fontsize=8, color="#5c6774")
        fig.subplots_adjust(left=0.08, right=0.98, bottom=0.20, top=0.80)
        fig.savefig(destination, bbox_inches="tight", metadata={"Title": "Prism structural scaling",
                    "Author": "Prism reproducibility experiment", "Subject": "Structural counts, not timings"})
        fig.savefig(destination.with_suffix(".png"), dpi=180, bbox_inches="tight")
        plt.close(fig)
    return True


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sizes", type=int, nargs="+", default=list(DEFAULT_SIZES))
    parser.add_argument("--no-plot", action="store_true")
    arguments = parser.parse_args()
    if any(n < 3 for n in arguments.sizes):
        parser.error("sizes must be at least 3 so all classes occur")
    package = Path(__file__).resolve().parents[1]
    results = package / "results"
    paper = package / "paper"
    results.mkdir(parents=True, exist_ok=True)
    paper.mkdir(parents=True, exist_ok=True)
    report = {
        "status": "passed", "experiment": "structural scaling",
        "python": sys.version, "q": 3, "r": 8,
        "caveats": [
            "This is not a wall-clock benchmark or an implemented finger-tree comparison.",
            "The flat scan actually inspects every input record.",
            "Routes, node visits, node copies, histogram cells and tag cells are distinct event categories.",
            "Route-table validation and map construction also cost time; zero leaf reads does not mean zero work.",
            "Sources stay alive during updates; reclamation and payload work are excluded.",
            "Constant self-concat allocation is the standard equal-height AVL join property, not a novelty claim.",
        ],
        "cases": [],
    }
    for n in arguments.sizes:
        case = run_case(n)
        report["cases"].append(case)
        print(f"PASS n={n}: routes={case['filter']['counts']['projection_routes']}, "
              f"map_nodes={case['erase_merge']['counts']['node_copies']}, "
              f"join_nodes={case['self_concat']['counts']['node_copies']}, "
              f"range_nodes={case['middle_erase']['counts']['node_copies']}", flush=True)
    verification_path = results / "verification.json"
    if verification_path.exists():
        verification = json.loads(verification_path.read_text(encoding="utf-8"))
        assert verification["status"] == "passed"
        report["sparse_survivor_regression"] = verification["sections"]["sparse_survivors"]["cases"]
    else:
        report["sparse_survivor_regression"] = None
        report["caveats"].append("Run test_prism.py to include the sparse-survivor regression evidence.")
    report["source_sha256"] = {
        filename: hashlib.sha256((package / "code" / filename).read_bytes()).hexdigest()
        for filename in ("prism_core.py", "experiment_prism.py")
    }
    write_csv(report, results / "scaling.csv")
    write_tex(report, paper / "scaling_results.tex")
    report["plot_created"] = False if arguments.no_plot else write_plot(report, paper / "scaling_plot.pdf")
    (results / "scaling.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"RESULT {results / 'scaling.json'}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
