"""Empirical scaling benchmarks for BranchJaccardIndex vs. Naive Set-Scan Baseline.

Generates:
  - branch_jaccard_benchmarks.json
  - fig_bj_benchmarks.pdf / .png
"""

from __future__ import annotations

import json
import math
import random
import time
from typing import List

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from branch_jaccard import BranchJaccardIndex


def run_benchmarks() -> dict:
    # Measure across n from 1024 to 65536 (64x scaling)
    ns = [1024, 2048, 4096, 8192, 16384, 32768, 65536]
    rng = random.Random(2026)

    res = {
        "ns": ns,
        "bj_intersect_us": [],
        "naive_intersect_us": [],
        "bj_jaccard_us": [],
        "naive_jaccard_us": [],
        "bj_build_ms": [],
        "dirty_counts": [],
        "m_values": [],
        "B_values": [],
    }

    for n in ns:
        # Alphabet size ~ n // 3 (realistic mix of unique & repeated items)
        init = [rng.randint(0, n // 3) for _ in range(n)]
        # Use theoretically optimal m = round(n^{1/4}) blocks, B = ceil(n / m)
        # Note: for n = 65536, m = 16, B = 4096, m^4 = 65536!
        # For even tighter query latency in practice, let's test m = max(4, int(round(n**0.25 * 1.4)))
        # Wait: let's use exact m = max(4, round(n**0.25)) so empirical scaling matches Theorem 1!
        m = max(4, int(round(n ** 0.25)))
        B = math.ceil(n / m)
        T = max(8, B // 4)  # moderate checkpoint period so multiple versions sit at distance <= T

        t0 = time.perf_counter()
        bj = BranchJaccardIndex(init, block_size=B, checkpoint_period=T)
        build_ms = (time.perf_counter() - t0) * 1e3
        res["bj_build_ms"].append(build_ms)
        res["m_values"].append(bj.m)
        res["B_values"].append(bj.B)

        # Create 2 distinct branches at distance ~ 16 edits from checkpoint 0
        v1 = 0
        arr1 = list(init)
        for _ in range(16):
            p = rng.randrange(n)
            val = rng.randint(0, n // 2)
            v1 = bj.update(v1, p, val)
            arr1[p] = val

        v2 = 0
        arr2 = list(init)
        for _ in range(16):
            p = rng.randrange(n)
            val = rng.randint(0, n // 2)
            v2 = bj.update(v2, p, val)
            arr2[p] = val

        # Benchmark cross-version range_intersect over large ranges (~70% of array)
        # Use randomized non-block-aligned boundaries!
        queries = []
        for _ in range(30):
            l1 = rng.randint(0, n // 6)
            r1 = rng.randint((5 * n) // 6, n)
            l2 = rng.randint(0, n // 6)
            r2 = rng.randint((5 * n) // 6, n)
            queries.append((l1, r1, l2, r2))

        # Verify exact match on first query!
        q0 = queries[0]
        assert bj.range_intersect(v1, q0[0], q0[1], v2, q0[2], q0[3]) == len(
            set(arr1[q0[0]:q0[1]]) & set(arr2[q0[2]:q0[3]])
        )

        # Time BranchJaccard range_intersect
        t0 = time.perf_counter()
        for l1, r1, l2, r2 in queries:
            _ = bj.range_intersect(v1, l1, r1, v2, l2, r2)
        res["bj_intersect_us"].append((time.perf_counter() - t0) / len(queries) * 1e6)

        # Time Naive set intersection
        t0 = time.perf_counter()
        for l1, r1, l2, r2 in queries:
            _ = len(set(arr1[l1:r1]) & set(arr2[l2:r2]))
        res["naive_intersect_us"].append((time.perf_counter() - t0) / len(queries) * 1e6)

        # Time BranchJaccard range_jaccard
        t0 = time.perf_counter()
        for l1, r1, l2, r2 in queries:
            _ = bj.range_jaccard(v1, l1, r1, v2, l2, r2)
        res["bj_jaccard_us"].append((time.perf_counter() - t0) / len(queries) * 1e6)

        # Time Naive Jaccard
        t0 = time.perf_counter()
        for l1, r1, l2, r2 in queries:
            s1 = set(arr1[l1:r1])
            s2 = set(arr2[l2:r2])
            _ = len(s1 & s2) / len(s1 | s2)
        res["naive_jaccard_us"].append((time.perf_counter() - t0) / len(queries) * 1e6)

        # Also measure average dirty-color count (scales as O(n^{3/4}) vs n!)
        total_dirty = 0
        for l1, r1, l2, r2 in queries:
            _, _, _, _, d1, _ = bj._collect_boundary_and_deltas(bj._versions[v1], l1, r1)
            _, _, _, _, d2, _ = bj._collect_boundary_and_deltas(bj._versions[v2], l2, r2)
            total_dirty += len(d1 | d2)
        res["dirty_counts"].append(total_dirty / len(queries))

    return res


def make_figure(res: dict) -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.4,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    c_bj = "#0E6251"    # deep teal
    c_nv = "#A04000"    # burnt sienna
    c_alt = "#1B4F72"   # deep navy

    x = np.array(res["ns"])
    fig, axes = plt.subplots(1, 3, figsize=(10.5, 3.4), dpi=300)

    # Panel (a): Cross-version range_intersect latency
    ax = axes[0]
    ax.plot(x, res["bj_intersect_us"], "-o", color=c_bj, lw=2.0, ms=5, label="BranchJaccard — $\\widetilde{O}(n^{3/4})$")
    ax.plot(x, res["naive_intersect_us"], "--s", color=c_nv, lw=1.8, ms=5, label="Naive Set Scan — $\\Theta(n)$")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.set_title("(a) Cross-Version $|S_1 \\cap S_2|$")
    ax.set_xlabel("Array size $n$")
    ax.set_ylabel("Query time ($\\mu$s, log)")
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(frameon=False, loc="upper left", fontsize=7.8)

    # Panel (b): Cross-version exact Jaccard similarity latency
    ax = axes[1]
    ax.plot(x, res["bj_jaccard_us"], "-o", color=c_bj, lw=2.0, ms=5, label="BranchJaccard — $\\widetilde{O}(n^{3/4})$")
    ax.plot(x, res["naive_jaccard_us"], "--s", color=c_nv, lw=1.8, ms=5, label="Naive Jaccard — $\\Theta(n)$")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.set_title("(b) Exact Jaccard $|S_1 \\cap S_2|/|S_1 \\cup S_2|$")
    ax.set_xlabel("Array size $n$")
    ax.set_ylabel("Query time ($\\mu$s, log)")
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(frameon=False, loc="upper left", fontsize=7.8)

    # Panel (c): Dirty colors touched vs full range size (~0.8n)
    ax = axes[2]
    ax.plot(x, res["dirty_counts"], "-^", color=c_alt, lw=2.0, ms=5, label="Dirty Colors $|C_{\\mathrm{dirty}}|$ ($O(n^{3/4})$)")
    ax.plot(x, 0.8 * x, "--s", color=c_nv, lw=1.8, ms=5, label="Full Range Elements ($\\approx 0.8n$)")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.set_title("(c) Elements Inspected per Query")
    ax.set_xlabel("Array size $n$")
    ax.set_ylabel("Count (log scale)")
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(frameon=False, loc="upper left", fontsize=7.8)

    fig.tight_layout(pad=1.2)
    fig.savefig("fig_bj_benchmarks.pdf", bbox_inches="tight")
    fig.savefig("fig_bj_benchmarks.png", dpi=200, bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    res = run_benchmarks()
    with open("branch_jaccard_benchmarks.json", "w") as f:
        json.dump(res, f, indent=2)
    make_figure(res)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
