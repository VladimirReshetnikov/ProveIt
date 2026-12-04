"""Writes the LaTeX table bodies of the paper from the CSV files.

    python3 experiments/make_tables.py experiments/results paper
"""

import csv
import os
import sys

NAMES = {"hourglass": "Hourglass", "two_stacks": "Two-Stacks", "slot_tree": "slot tournament tree",
         "radix": "radix heap, redistributing"}
WORK = {"fifo": "equal (FIFO)", "jitter": "within 25\\,\\%", "uniform": "uniform", "loguniform": "log-uniform"}


def read(path):
    with open(path, newline="") as f:
        return list(csv.DictReader(f))


def steady(results):
    rows = read(os.path.join(results, "steady_state.csv"))
    sizes = (1 << 10, 1 << 14, 1 << 18)
    out = []
    for kind in ("fifo", "jitter", "uniform", "loguniform"):
        first = True
        for st in ("hourglass", "two_stacks", "radix", "slot_tree"):
            sel = {int(r["w"]): r for r in rows if r["workload"] == kind and r["structure"] == st}
            if not sel:
                continue
            cells = ["%.2f" % float(sel[w]["ops_per_item"]) for w in sizes]
            live = ["%s" % format(round(float(sel[w]["mean_live"])), ",").replace(",", "{,}") for w in sizes]
            levels = sel[sizes[-1]]["max_levels"] if st == "hourglass" else ""
            out.append("%s & %s & %s & %s & %s \\\\" % (
                WORK[kind] if first else "", NAMES[st], " & ".join(cells),
                live[-1] if first else "", levels))
            first = False
        out.append("\\addlinespace")
    return "\n".join(out[:-1]) + "\n"


def bulk(results):
    rows = read(os.path.join(results, "bulk_jump.csv"))
    out = []
    for kind in ("uniform", "loguniform"):
        first = True
        for delta in sorted({int(r["delta"]) for r in rows}):
            sel = {r["structure"]: r for r in rows if r["workload"] == kind and int(r["delta"]) == delta}
            h, s = sel["hourglass"], sel["slot_tree"]
            assert h["expired"] == s["expired"] and h["live_before"] == s["live_before"]
            out.append("%s & %s & %s & %s & %s \\\\" % (
                (WORK[kind] + ", " + format(int(h["live_before"]), ",").replace(",", "{,}") + " live") if first else "",
                format(delta, ",").replace(",", "{,}"),
                format(int(h["expired"]), ",").replace(",", "{,}"),
                format(int(h["ops"]), ",").replace(",", "{,}"),
                format(int(s["ops"]), ",").replace(",", "{,}")))
            first = False
        out.append("\\addlinespace")
    return "\n".join(out[:-1]) + "\n"


def cpp(results):
    rows = read(os.path.join(results, "cpp_bench.csv"))
    label = {"max64": "64-bit maximum", "top32": "top-32 merge", "sketch4096": "4\\,kB sketch union"}
    out = []
    for monoid in ("max64", "top32", "sketch4096"):
        first = True
        for kind in ("fifo", "uniform", "loguniform"):
            sel = [r for r in rows if r["monoid"] == monoid and r["workload"] == kind]
            wmax = max(int(r["w"]) for r in sel)
            pair = {r["structure"]: r for r in sel if int(r["w"]) == wmax}
            h, s = pair["hourglass"], pair["slot_tree"]
            th, ts = float(h["ns_per_item"]) / 1000, float(s["ns_per_item"]) / 1000
            out.append("%s & %s & %s & %.2f & %.2f & %.2f & %.2f & %.1f \\\\" % (
                label[monoid] if first else "", WORK[kind],
                format(int(float(h["mean_live"])), ",").replace(",", "{,}"),
                float(h["ops_per_item"]), float(s["ops_per_item"]), th, ts, ts / th))
            first = False
        out.append("\\addlinespace")
    return "\n".join(out[:-1]) + "\n"


def main(results, out):
    for name, make in (("tab_steady.tex", steady), ("tab_bulk.tex", bulk), ("tab_cpp.tex", cpp)):
        with open(os.path.join(out, name), "w") as f:
            f.write(make(results))
        print("wrote", os.path.join(out, name))


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "experiments/results",
         sys.argv[2] if len(sys.argv) > 2 else "paper")
