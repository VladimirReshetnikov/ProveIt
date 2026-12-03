"""Draw the measurement figure of the paper from the CSVs of experiments.py.

Usage:  python bench/make_figure.py DATADIR OUT.png
"""

import csv
import os
import sys

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt          # noqa: E402

EIM = "#1f5fa8"         # the elastic interval map, everywhere
EIM_LIGHT = "#7fa8d6"
BASE = "#6b6b6b"        # the lazy-offset baseline, everywhere

RC = {
    "font.size": 9, "axes.titlesize": 9, "axes.labelsize": 9,
    "legend.fontsize": 8, "xtick.labelsize": 7, "ytick.labelsize": 7,
    "axes.spines.top": False, "axes.spines.right": False,
    "xtick.direction": "out", "ytick.direction": "out",
    "axes.titleweight": "regular", "axes.titlelocation": "left",
    "legend.frameon": False, "savefig.dpi": 400, "savefig.bbox": "tight",
}


def rows(path):
    with open(path) as fh:
        return list(csv.DictReader(fh))


def kfmt(v, _pos=None):
    v = int(round(v))
    if v >= 1024 and v % 1024 == 0:
        return f"{v // 1024}k"
    return str(v)


def draw(datadir, own_style=True, letters=True):
    if own_style:
        plt.rcParams.update(RC)
    e1 = rows(os.path.join(datadir, "e1_straddlers.csv"))
    e2 = rows(os.path.join(datadir, "e2_scaling.csv"))
    e3 = rows(os.path.join(datadir, "e3_stab.csv"))

    fig, (a, b, c) = plt.subplots(1, 3, figsize=(7.95, 2.8), gridspec_kw={"wspace": 0.62})

    # (a) edit cost against the number of straddling intervals
    s = [int(r["straddlers"]) for r in e1]
    ea = [float(r["eim_alloc_mean"]) for r in e1]
    bv = [float(r["base_visit_mean"]) for r in e1]
    a.plot(s, bv, "-s", color=BASE, ms=3.5, lw=1.2)
    a.plot(s, ea, "-o", color=EIM, ms=4, lw=1.8)
    a.set_xscale("symlog", linthresh=1, linscale=0.5)
    a.set_yscale("log")
    a.set_xticks([0, 1, 16, 256, 4096])
    a.set_xticklabels(["0", "1", "16", "256", "4k"])
    a.set_xlim(-0.3, 40000)
    a.set_ylim(4, 60000)
    a.set_yticks([10, 100, 1000, 10000])
    a.set_yticklabels(["10", "100", "1k", "10k"])
    a.minorticks_off()
    a.set_xlabel("intervals straddling the edit point")
    a.set_ylabel("nodes touched per gap insertion")
    a.set_title("Edit cost ignores straddlers")
    a.text(0.35, 6000, "lazy-offset tree\n(nodes visited)", color=BASE, fontsize=8, ha="left", va="center")
    a.text(0.35, 9, "elastic map (nodes allocated)", color=EIM, fontsize=8, ha="left", va="center")

    # (b) nodes allocated per update against n
    marks = {"remove": "v", "insert": "^", "delete_gap": "D", "insert_gap": "o"}
    names = {"remove": "remove", "insert": "insert", "delete_gap": "delete gap",
             "insert_gap": "insert gap"}
    for op in ("remove", "insert", "delete_gap", "insert_gap"):
        sel = [r for r in e2 if r["op"] == op]
        xs = [int(r["n"]) for r in sel]
        ys = [float(r["alloc_mean"]) for r in sel]
        b.plot(xs, ys, "-", marker=marks[op], color=EIM, ms=3.5, lw=1.2)
        dy = {"insert": 5, "delete_gap": -6}.get(op, 0)
        b.text(xs[-1] * 1.3, ys[-1] + dy, names[op], color=EIM, fontsize=8, va="center")
    b.set_xscale("log", base=2)
    b.set_xticks([2 ** 8, 2 ** 10, 2 ** 12, 2 ** 14, 2 ** 16])
    b.set_xticklabels(["256", "1k", "4k", "16k", "64k"])
    b.minorticks_off()
    b.set_xlim(2 ** 7.6, 2 ** 20.4)
    b.set_ylim(0, 150)
    b.set_xlabel("intervals stored, $n$")
    b.set_ylabel("nodes allocated per update")
    b.set_title("Updates grow with log $n$")

    # (c) nodes inspected by a stabbing query against answer size
    sel = [r for r in e3 if int(r["k"]) > 0]
    k = [int(r["k"]) for r in sel]
    both = [float(r["eim_visit_both_trees"]) for r in sel]
    one = [float(r["eim_visit_one_tree"]) for r in sel]
    base = [float(r["base_visit"]) for r in sel]
    c.plot(k, base, "-s", color=BASE, ms=3.5, lw=1.2)
    c.plot(k, both, "-o", color=EIM, ms=4, lw=1.8)
    c.plot(k, one, "--o", color=EIM_LIGHT, ms=3, lw=1.2)
    c.set_xscale("log")
    c.set_yscale("log")
    c.set_xticks([1, 16, 256, 4096])
    c.set_xticklabels(["1", "16", "256", "4k"])
    c.set_yticks([1, 10, 100, 1000, 10000])
    c.set_yticklabels(["1", "10", "100", "1k", "10k"])
    c.minorticks_off()
    c.set_xlim(0.6, 40000)
    c.set_ylim(1.5, 150000)
    c.set_xlabel("intervals reported, $k$")
    c.set_ylabel("nodes inspected per query")
    c.set_title("Stabbing is output-sensitive")
    c.text(0.8, 30000, "lazy-offset tree", color=BASE, fontsize=8, va="center")
    c.text(35000, 14, "elastic map,\nboth endpoints", color=EIM, fontsize=8, va="center", ha="right")
    c.text(2.2, 2.6, "one endpoint", color=EIM_LIGHT, fontsize=8, va="center")

    for ax, letter in ((a, "a"), (b, "b"), (c, "c")):
        if not letters:
            break
        ax.text(-0.22, 1.06, letter, transform=ax.transAxes, fontsize=10, fontweight="bold",
                va="bottom", ha="left")
    return fig


if __name__ == "__main__":
    fig = draw(sys.argv[1])
    fig.savefig(sys.argv[2])
