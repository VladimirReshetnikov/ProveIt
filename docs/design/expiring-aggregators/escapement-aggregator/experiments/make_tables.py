"""Builds the LaTeX tables of the paper from the CSV files.

Run:  python3 experiments/make_tables.py [results directory] [output directory]
"""

import csv
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
NAMES = {"uniform": "uniform on $[1,W]$", "loguniform": "log-uniform on $[1,W]$",
         "jitter": "within 25\\,\\% of $W$"}
COLS = ["escapement1", "escapement2", "escapement3", "hourglass", "slot_tree"]


def read(path):
    with open(path, newline="") as f:
        return list(csv.DictReader(f))


def density_table(rows):
    out = []
    for kind in ("uniform", "loguniform", "jitter"):
        first = True
        for d in ("0.25", "1", "4", "16", "64"):
            cell = {r["structure"]: float(r["ops_per_value"]) for r in rows
                    if r["lifetimes"] == kind and r["density"] == d}
            line = (NAMES[kind] if first else "") + " & " + d
            for c in COLS:
                line += " & %.2f" % cell[c]
            out.append(line + r" \\")
            first = False
        if kind != "jitter":
            out.append(r"\addlinespace")
    return "\n".join(out) + "\n"


def horizon_table(rows):
    out = []
    for r in sorted({int(r["horizon"]) for r in rows}):
        cell = {x["structure"]: x for x in rows if int(x["horizon"]) == r}
        line = "$2^{%d}$" % (r.bit_length() - 1)
        for c in COLS[:3]:
            line += " & %.2f & %.2f" % (float(cell[c]["ops_per_tick"]),
                                         float(cell[c]["tick_bound"])
                                         + 4 * float(cell[c]["value_bound"]))
        line += " & %.2f" % float(cell["hourglass"]["ops_per_tick"])
        out.append(line + r" \\")
    return "\n".join(out) + "\n"


def main(res, out):
    with open(os.path.join(out, "tab_density.tex"), "w") as f:
        f.write(density_table(read(os.path.join(res, "density.csv"))))
    with open(os.path.join(out, "tab_horizon.tex"), "w") as f:
        f.write(horizon_table(read(os.path.join(res, "horizon.csv"))))


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "results"),
         sys.argv[2] if len(sys.argv) > 2 else os.path.join(HERE, "..", "paper"))
