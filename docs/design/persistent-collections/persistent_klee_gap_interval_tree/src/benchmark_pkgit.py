"""Empirical scaling benchmarks for PersistentKleeGapIntervalTree (PKGIT)
against PersistentIntervalTreeBaseline (max-high augmented persistent interval tree).

Generates:
  - pkgit_benchmarks.json
  - fig_pkgit_benchmarks.pdf / .png (publication-grade 2x2 figure)
"""

from __future__ import annotations

import json
import random
import time
from typing import Dict, List, Tuple

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from pkgit import PersistentKleeGapIntervalTree
from pkgit_baselines import PersistentIntervalTreeBaseline


def build_trees(intervals: List[Tuple[float, float, float]]):
    p = PersistentKleeGapIntervalTree.empty()
    b = PersistentIntervalTreeBaseline.empty()
    for lo, hi, w in intervals:
        p = p.insert(lo, hi, w)
        b = b.insert(lo, hi, w)
    return p, b


def run_benchmarks() -> dict:
    ns = [128, 512, 2048, 8192, 32768]
    rng = random.Random(2026)

    w1_stab = {"pkgit": [], "itree": []}
    w2_peak = {"pkgit": [], "itree": []}
    w3_slot = {"pkgit": [], "itree": []}
    w4_upd = {"pkgit_ins": [], "itree_ins": [], "pkgit_klee": [], "itree_klee": []}

    for n in ns:
        # Generate n overlapping intervals across [0, 10000) with realistic density
        # Half span wide overlapping windows (inducing Theta(n) overlap at midpoint),
        # half are shorter local reservations leaving occasional free gaps near margins.
        intervals: List[Tuple[float, float, float]] = []
        for i in range(n):
            if i % 2 == 0:
                lo = rng.uniform(1000.0, 4500.0)
                hi = rng.uniform(5500.0, 9000.0)
            else:
                lo = rng.uniform(500.0, 9200.0)
                hi = lo + rng.uniform(5.0, 150.0)
            w = rng.uniform(1.0, 10.0)
            intervals.append((lo, hi, w))

        pk, it = build_trees(intervals)
        assert pk.segment_count() <= 2 * n - 1

        # Workload 1: Point stabbing at dense midpoint x = 5000.0
        reps_pk = 1000
        t0 = time.perf_counter()
        for _ in range(reps_pk):
            _ = pk.stab(5000.0)
        w1_stab["pkgit"].append((time.perf_counter() - t0) / reps_pk * 1e6)

        reps_it = 200 if n <= 2048 else (40 if n <= 8192 else 10)
        t0 = time.perf_counter()
        for _ in range(reps_it):
            _ = it.stab(5000.0)
        w1_stab["itree"].append((time.perf_counter() - t0) / reps_it * 1e6)

        # Workload 2: Windowed peak overlap over [2000.0, 8000.0)
        reps_pk = 500
        t0 = time.perf_counter()
        for _ in range(reps_pk):
            _ = pk.peak_overlap_range(2000.0, 8000.0)
        w2_peak["pkgit"].append((time.perf_counter() - t0) / reps_pk * 1e6)

        reps_it = 40 if n <= 512 else (10 if n <= 2048 else (4 if n <= 8192 else 2))
        t0 = time.perf_counter()
        for _ in range(reps_it):
            _ = it.peak_overlap_range(2000.0, 8000.0)
        w2_peak["itree"].append((time.perf_counter() - t0) / reps_it * 1e6)

        # Workload 3: First-fit free slot search earliest_free_slot(400.0, 9600.0, 50.0)
        reps_pk = 500
        t0 = time.perf_counter()
        for _ in range(reps_pk):
            _ = pk.earliest_free_slot(400.0, 9600.0, 50.0)
        w3_slot["pkgit"].append((time.perf_counter() - t0) / reps_pk * 1e6)

        t0 = time.perf_counter()
        for _ in range(reps_it):
            _ = it.earliest_free_slot(400.0, 9600.0, 50.0)
        w3_slot["itree"].append((time.perf_counter() - t0) / reps_it * 1e6)

        # Workload 4: Persistent insert + delete cost & global klee_measure()
        reps_u = 300
        t0 = time.perf_counter()
        for k in range(reps_u):
            lo_u = 100.0 + (k % 50) * 17.3
            hi_u = lo_u + 250.0
            pk2 = pk.insert(lo_u, hi_u, 2.5)
            _ = pk2.delete(lo_u, hi_u, 2.5)
        w4_upd["pkgit_ins"].append((time.perf_counter() - t0) / (2 * reps_u) * 1e6)

        t0 = time.perf_counter()
        for k in range(reps_u):
            lo_u = 100.0 + (k % 50) * 17.3
            hi_u = lo_u + 250.0
            it2 = it.insert(lo_u, hi_u, 2.5)
            _ = it2.delete(lo_u, hi_u, 2.5)
        w4_upd["itree_ins"].append((time.perf_counter() - t0) / (2 * reps_u) * 1e6)

        reps_k = 5000
        t0 = time.perf_counter()
        for _ in range(reps_k):
            _ = pk.klee_measure()
        w4_upd["pkgit_klee"].append((time.perf_counter() - t0) / reps_k * 1e6)

        t0 = time.perf_counter()
        for _ in range(reps_it):
            _ = it.klee_measure()
        w4_upd["itree_klee"].append((time.perf_counter() - t0) / reps_it * 1e6)

    return {
        "ns": ns,
        "w1_stab": w1_stab,
        "w2_peak": w2_peak,
        "w3_slot": w3_slot,
        "w4_upd": w4_upd,
    }


def make_figure(res: dict) -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.5,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    c_pk = "#145A32"    # deep forest green
    c_it = "#922B21"    # deep crimson
    c_alt = "#1B4F72"   # deep navy

    x = np.array(res["ns"])
    fig, axes = plt.subplots(2, 2, figsize=(9.2, 6.2), dpi=300)

    # Panel (a): Point stabbing
    ax = axes[0, 0]
    ax.plot(x, res["w1_stab"]["pkgit"], "-o", color=c_pk, lw=2.0, ms=5, label="PKGIT (Ours) — $O(\\log n)$")
    ax.plot(x, res["w1_stab"]["itree"], "--s", color=c_it, lw=1.8, ms=5, label="Interval Tree — $\\Theta(n)$")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.set_title("(a) Dense Point Stabbing $\\mathrm{stab}(x)$")
    ax.set_xlabel("Active intervals $n$")
    ax.set_ylabel("Time per op ($\\mu$s, log scale)")
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(frameon=False, loc="upper left")

    # Panel (b): Windowed peak overlap
    ax = axes[0, 1]
    ax.plot(x, res["w2_peak"]["pkgit"], "-o", color=c_pk, lw=2.0, ms=5, label="PKGIT (Ours) — $O(\\log n)$")
    ax.plot(x, res["w2_peak"]["itree"], "--s", color=c_it, lw=1.8, ms=5, label="Interval Tree — $\\Theta(n \\log n)$")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.set_title("(b) Windowed Peak Overlap $[a, b)$")
    ax.set_xlabel("Active intervals $n$")
    ax.set_ylabel("Time per op ($\\mu$s, log scale)")
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(frameon=False, loc="upper left")

    # Panel (c): First-fit free slot
    ax = axes[1, 0]
    ax.plot(x, res["w3_slot"]["pkgit"], "-o", color=c_pk, lw=2.0, ms=5, label="PKGIT (Ours) — $O(\\log n)$")
    ax.plot(x, res["w3_slot"]["itree"], "--s", color=c_it, lw=1.8, ms=5, label="Interval Tree — $\\Theta(n \\log n)$")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.set_title("(c) First-Fit Free Slot Search $[a, b, d)$")
    ax.set_xlabel("Active intervals $n$")
    ax.set_ylabel("Time per op ($\\mu$s, log scale)")
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(frameon=False, loc="upper left")

    # Panel (d): Global Klee measure & persistent insert/delete
    ax = axes[1, 1]
    ax.plot(x, res["w4_upd"]["pkgit_klee"], "-^", color=c_alt, lw=2.0, ms=5, label="PKGIT Klee Measure — $O(1)$")
    ax.plot(x, res["w4_upd"]["pkgit_ins"], "-o", color=c_pk, lw=2.0, ms=5, label="PKGIT Insert/Delete — $O(\\log n)$")
    ax.plot(x, res["w4_upd"]["itree_ins"], ":d", color="#B7950B", lw=1.8, ms=5, label="Interval Tree Ins/Del — $O(\\log n)$")
    ax.plot(x, res["w4_upd"]["itree_klee"], "--s", color=c_it, lw=1.8, ms=5, label="Interval Tree Klee — $\\Theta(n \\log n)$")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.set_title("(d) Global Klee Measure & Persistent Updates")
    ax.set_xlabel("Active intervals $n$")
    ax.set_ylabel("Time per op ($\\mu$s, log scale)")
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.set_ylim(0.04, 1.5e6)
    ax.legend(frameon=False, loc="upper left", fontsize=7.6, ncol=1)

    fig.tight_layout(pad=1.4)
    fig.savefig("fig_pkgit_benchmarks.pdf", bbox_inches="tight")
    fig.savefig("fig_pkgit_benchmarks.png", dpi=200, bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    res = run_benchmarks()
    with open("pkgit_benchmarks.json", "w") as f:
        json.dump(res, f, indent=2)
    make_figure(res)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
