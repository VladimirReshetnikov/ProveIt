"""Draw the measurement figure of the paper from the CSVs of experiments.py.

Usage:  python bench/make_figure.py DATADIR OUT.png
"""

import csv
import math
import os
import sys

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt          # noqa: E402

TREE = "#1b6f6a"        # the Fenchel tree, everywhere
TREE_LIGHT = "#7fb8b3"
REF = "#6b6b6b"         # references that are not measurements of the tree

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


def pow2(ax, lo, hi, step):
    ticks = [2 ** k for k in range(lo, hi + 1, step)]
    ax.set_xscale("log", base=2)
    ax.set_xticks(ticks)
    ax.set_xticklabels([f"$2^{{{k}}}$" for k in range(lo, hi + 1, step)])
    ax.minorticks_off()


def merge_ratios(e2, kind):
    """allocated / (m log2(n/m + 1) + log2 n) for every run of one kind."""
    out = []
    for r in e2:
        if r["kind"] == kind:
            n, m = int(r["edges_large"]), int(r["edges_small"])
            out.append(int(r["allocated"]) / (m * math.log2(n / m + 1) + math.log2(n)))
    return out


def draw(datadir, own_style=True, letters=True):
    if own_style:
        plt.rcParams.update(RC)
    e1 = rows(os.path.join(datadir, "e1_local.csv"))
    e2 = rows(os.path.join(datadir, "e2_merge.csv"))
    e3 = rows(os.path.join(datadir, "e3_end_to_end.csv"))
    e4 = rows(os.path.join(datadir, "e4_versions.csv"))

    fig, ((a, b), (c, d)) = plt.subplots(2, 2, figsize=(7.2, 5.4),
                                         gridspec_kw={"wspace": 0.5, "hspace": 0.62})

    # (a) one operation against the number of edges
    series = [("clamp_slopes", "clamp slopes", "-", "s", TREE, 0),
              ("restrict", "restrict", "-", "^", TREE, 0),
              ("add_kink", "add kink", "-", "o", TREE, 0),
              ("eval (visits)", "evaluate", "--", "o", TREE_LIGHT, 6),
              ("conj", "conjugate", "-", "D", TREE, 8)]
    for key, label, ls, mk, col, dy in series:
        sel = [r for r in e1 if r["state"] == "plain" and r["operation"] == key]
        xs = [int(r["edges"]) for r in sel]
        ys = [float(r["mean"]) for r in sel]
        a.plot(xs, ys, ls, marker=mk, color=col, ms=3.2, lw=1.3, clip_on=False)
        a.text(xs[-1] * 1.5, ys[-1] + dy, label, color=col, fontsize=8, va="center")
    pow2(a, 7, 18, 3)
    a.set_xlim(2 ** 6.5, 2 ** 23.6)
    a.set_ylim(0, 150)
    a.set_xlabel("edges stored, $n$")
    a.set_ylabel("nodes per operation")
    a.set_title("Edits: log $n$. Symmetries: one node")

    # (b) merge: nodes allocated against the size of the smaller argument
    N = "131072"
    for kind, mk, col, lab, ly in (("quadratic pieces", "s", TREE, "quadratic pieces", 3.0),
                                   ("kinks", "o", TREE_LIGHT, "kinks", 0.33)):
        sel = [r for r in e2 if r["edges_large"] == N and r["kind"] == kind]
        xs = [int(r["edges_small"]) for r in sel]
        ys = [int(r["allocated"]) for r in sel]
        b.plot(xs, ys, "-", marker=mk, color=col, ms=3.2, lw=1.3)
        k = len(xs) // 2
        b.text(xs[k], ys[k] * ly, lab, color=col, fontsize=8, va="center",
               ha="right" if ly > 1 else "left")
    gx = [2 ** k for k in range(0, 18)]
    b.plot(gx, [int(N) + x for x in gx], "-", color=REF, lw=1.0)
    b.text(1.2, (int(N) + 1) * 2.6, "array merge: $n+m$ writes", color=REF, fontsize=8,
           va="center", ha="left")
    b.set_xscale("log", base=2)
    b.set_yscale("log")
    b.set_xticks([2 ** k for k in range(0, 18, 4)])
    b.set_xticklabels([f"$2^{{{k}}}$" for k in range(0, 18, 4)])
    b.set_yticks([100, 1e3, 1e4, 1e5, 1e6])
    b.set_yticklabels(["100", "1k", "10k", "100k", "1M"])
    b.minorticks_off()
    b.set_xlim(2 ** -0.6, 2 ** 18.6)
    b.set_ylim(60, 4e6)
    b.set_xlabel("edges of the smaller argument, $m$")
    b.set_ylabel("nodes allocated")
    b.set_title("Sum of $n=2^{17}$ and $m$ edges")

    # (c) two dynamic programs: allocations per input element
    labels = {"isotonic L1, random data": ("isotonic, random", "s", TREE),
              "isotonic L1, falling data": ("isotonic, falling", "o", TREE),
              "fused lasso, random walk": ("fused lasso", "^", TREE_LIGHT)}
    for key, (label, mk, col) in labels.items():
        sel = [r for r in e3 if r["program"] == key]
        xs = [int(r["n"]) for r in sel]
        ys = [int(r["allocated"]) / int(r["n"]) for r in sel]
        c.plot(xs, ys, "-", marker=mk, color=col, ms=3.2, lw=1.3)
        c.text(xs[-1] * 1.3, ys[-1], label, color=col, fontsize=8, va="center")
    pow2(c, 8, 15, 1)
    c.set_xlim(2 ** 7.6, 2 ** 18.9)
    c.set_ylim(0, 160)
    c.set_xlabel("input length")
    c.set_ylabel("nodes per input element")
    c.set_title("Two dynamic programs")

    # (d) space of a retained history
    xs = [int(r["edges"]) for r in e4]
    ys = [float(r["new_nodes_per_version"]) for r in e4]
    d.plot(xs, xs, "-", color=REF, lw=1.0)
    d.plot(xs, ys, "-o", color=TREE, ms=3.6, lw=1.3)
    d.set_yscale("log")
    pow2(d, 7, 17, 2)
    d.set_xlim(2 ** 6.5, 2 ** 17.6)
    d.set_ylim(8, 4e5)
    d.set_yticks([10, 100, 1000, 10000, 100000])
    d.set_yticklabels(["10", "100", "1k", "10k", "100k"])
    d.minorticks_off()
    d.set_xlabel("edges stored, $n$")
    d.set_ylabel("new nodes per version")
    d.set_title("Space of 1000 retained versions")
    d.text(2 ** 12.4, 2 ** 12.4 * 2.8, "copying: $n$", color=REF, fontsize=8, ha="right", va="center")
    d.text(2 ** 12, 17, "shared structure: 33 to 57", color=TREE, fontsize=8, ha="center", va="center")

    for ax, letter in ((a, "a"), (b, "b"), (c, "c"), (d, "d")):
        if not letters:
            break
        ax.text(-0.24, 1.06, letter, transform=ax.transAxes, fontsize=10, fontweight="bold",
                va="bottom", ha="left")
    return fig


if __name__ == "__main__":
    fig = draw(sys.argv[1])
    fig.savefig(sys.argv[2])
