"""Empirical asymptotic scaling benchmarks for ActedPersistentFingerTree (APFT)
against PersistentImplicitAVL (RangeUpdateSequence) and StandardFingerTreeBaseline.

Generates:
  - benchmark_results.json (exact measured timings)
  - fig_benchmarks.pdf (publication-quality 2x2 vector figure for the LaTeX paper)
"""

from __future__ import annotations

import json
import time
from typing import Dict, List

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from apft import ActedPersistentFingerTree, IntAffineAssignSumMinMaxAlgebra
from baselines import PersistentImplicitAVL, StandardFingerTreeBaseline


def bench_deque_sliding_window(ns: List[int], ops: int = 2000) -> Dict[str, List[float]]:
    """Workload 1: Persistent sliding-window deque (push_back + pop_front + measure_all)."""
    alg = IntAffineAssignSumMinMaxAlgebra()
    res = {"apft": [], "avl": [], "std_ft": []}
    for n in ns:
        data = list(range(n))
        t_apft = ActedPersistentFingerTree.from_iterable(alg, data)
        t_avl = PersistentImplicitAVL.from_iterable(alg, data)
        t_sft = StandardFingerTreeBaseline.from_iterable(alg, data)

        # Warm up 10 ops
        for k in range(10):
            _, t_apft = t_apft.push_back(k).pop_front()
            _, t_avl = t_avl.push_back(k).pop_front()
            _, t_sft = t_sft.push_back(k).pop_front()

        t0 = time.perf_counter()
        cur = t_apft
        for k in range(ops):
            cur = cur.push_back(k)
            _, cur = cur.pop_front()
            _ = cur.measure_all()
        res["apft"].append((time.perf_counter() - t0) / ops * 1e6)

        t0 = time.perf_counter()
        cur_a = t_avl
        for k in range(ops):
            cur_a = cur_a.push_back(k)
            _, cur_a = cur_a.pop_front()
            _ = cur_a.measure_all()
        res["avl"].append((time.perf_counter() - t0) / ops * 1e6)

        t0 = time.perf_counter()
        cur_s = t_sft
        for k in range(ops):
            cur_s = cur_s.push_back(k)
            _, cur_s = cur_s.pop_front()
        res["std_ft"].append((time.perf_counter() - t0) / ops * 1e6)
    return res


def bench_large_range_update(ns: List[int]) -> Dict[str, List[float]]:
    """Workload 2: Range affine/assign update over [n//4, 3*n//4) + query_range."""
    alg = IntAffineAssignSumMinMaxAlgebra()
    res = {"apft": [], "avl": [], "std_ft": []}
    for n in ns:
        data = list(range(n))
        t_apft = ActedPersistentFingerTree.from_iterable(alg, data)
        t_avl = PersistentImplicitAVL.from_iterable(alg, data)
        t_sft = StandardFingerTreeBaseline.from_iterable(alg, data)
        l, r = n // 4, (3 * n) // 4
        act = (2, 7)

        reps = 400
        t0 = time.perf_counter()
        cur = t_apft
        for _ in range(reps):
            cur = cur.apply_range(l, r, act)
            _ = cur.query_range(l, r)
        res["apft"].append((time.perf_counter() - t0) / reps * 1e6)

        t0 = time.perf_counter()
        cur_a = t_avl
        for _ in range(reps):
            cur_a = cur_a.apply_range(l, r, act)
            _ = cur_a.query_range(l, r)
        res["avl"].append((time.perf_counter() - t0) / reps * 1e6)

        # Standard Finger Tree is Theta(n), so scale reps down for large n
        s_reps = 20 if n <= 2000 else (5 if n <= 8000 else 2)
        t0 = time.perf_counter()
        cur_s = t_sft
        for _ in range(s_reps):
            cur_s = cur_s.apply_range(l, r, act)
            _ = cur_s.query_range(l, r)
        res["std_ft"].append((time.perf_counter() - t0) / s_reps * 1e6)
    return res


def bench_asymmetric_concat(ns: List[int], k: int = 8, reps: int = 1000) -> Dict[str, List[float]]:
    """Workload 3: Asymmetric persistent concat(small_k, big_N) with k = 8."""
    alg = IntAffineAssignSumMinMaxAlgebra()
    small_data = list(range(k))
    s_apft = ActedPersistentFingerTree.from_iterable(alg, small_data)
    s_avl = PersistentImplicitAVL.from_iterable(alg, small_data)
    res = {"apft": [], "avl": []}
    for n in ns:
        big_data = list(range(n))
        b_apft = ActedPersistentFingerTree.from_iterable(alg, big_data).apply_all((3, 1))
        b_avl = PersistentImplicitAVL.from_iterable(alg, big_data).apply_all((3, 1))

        t0 = time.perf_counter()
        for _ in range(reps):
            c = s_apft.concat(b_apft)
            _ = c.measure_all()
        res["apft"].append((time.perf_counter() - t0) / reps * 1e6)

        t0 = time.perf_counter()
        for _ in range(reps):
            c_a = s_avl.concat(b_avl)
            _ = c_a.measure_all()
        res["avl"].append((time.perf_counter() - t0) / reps * 1e6)
    return res


def bench_endpoint_localized_range(ns: List[int], k: int = 16, reps: int = 1000) -> Dict[str, List[float]]:
    """Workload 4: Finger-localized range update apply_range(0, k, act) near front."""
    alg = IntAffineAssignSumMinMaxAlgebra()
    res = {"apft": [], "avl": []}
    act = (0, 42)  # non-invertible range assignment
    for n in ns:
        data = list(range(n))
        t_apft = ActedPersistentFingerTree.from_iterable(alg, data)
        t_avl = PersistentImplicitAVL.from_iterable(alg, data)

        t0 = time.perf_counter()
        cur = t_apft
        for _ in range(reps):
            cur = cur.apply_range(0, k, act)
            _ = cur.query_range(0, k)
        res["apft"].append((time.perf_counter() - t0) / reps * 1e6)

        t0 = time.perf_counter()
        cur_a = t_avl
        for _ in range(reps):
            cur_a = cur_a.apply_range(0, k, act)
            _ = cur_a.query_range(0, k)
        res["avl"].append((time.perf_counter() - t0) / reps * 1e6)
    return res


def bench_branching_persistence(n: int = 16384, branches: int = 500) -> Dict[str, float]:
    """Workload 5: Adversarial branching persistence — apply_all + 500 independent
    branches popping from the SAME snapshot, verifying memoized O(1) amortization.
    """
    alg = IntAffineAssignSumMinMaxAlgebra()
    base_apft = ActedPersistentFingerTree.from_iterable(alg, range(n))
    base_avl = PersistentImplicitAVL.from_iterable(alg, range(n))

    t0 = time.perf_counter()
    snap = base_apft.apply_all((2, 5)).reverse()
    for b in range(branches):
        x, s1 = snap.pop_front()
        s2 = s1.push_front(x + b)
        _ = s2.measure_all()
    apft_us = (time.perf_counter() - t0) / branches * 1e6

    t0 = time.perf_counter()
    snap_a = base_avl.apply_all((2, 5)).reverse()
    for b in range(branches):
        x, s1 = snap_a.pop_front()
        s2 = s1.push_front(x + b)
        _ = s2.measure_all()
    avl_us = (time.perf_counter() - t0) / branches * 1e6

    return {"n": n, "branches": branches, "apft_us": apft_us, "avl_us": avl_us}


def make_figure(ns: List[int], w1: dict, w2: dict, w3: dict, w4: dict) -> None:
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

    c_apft = "#1B4F72"   # deep navy
    c_avl = "#B03A2E"    # muted crimson
    c_sft = "#1E8449"    # forest green

    fig, axes = plt.subplots(2, 2, figsize=(9.2, 6.2), dpi=300)
    x = np.array(ns)

    # Panel A: Sliding-window deque
    ax = axes[0, 0]
    ax.plot(x, w1["apft"], "-o", color=c_apft, lw=2.0, ms=5, label="APFT (Ours) — $O(1)$ amort.")
    ax.plot(x, w1["avl"], "--s", color=c_avl, lw=1.8, ms=5, label="Implicit AVL — $O(\\log n)$")
    ax.plot(x, w1["std_ft"], ":^", color=c_sft, lw=1.6, ms=5, label="Std. Finger Tree — $O(1)$ amort.")
    ax.set_xscale("log", base=2)
    ax.set_title("(a) Sliding-Window Deque (Push + Pop + Query)")
    ax.set_xlabel("Sequence size $n$")
    ax.set_ylabel("Time per op ($\\mu$s)")
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(frameon=False, loc="upper left")

    # Panel B: Large range update [n/4, 3n/4)
    ax = axes[0, 1]
    ax.plot(x, w2["apft"], "-o", color=c_apft, lw=2.0, ms=5, label="APFT (Ours) — $O(\\log n)$")
    ax.plot(x, w2["avl"], "--s", color=c_avl, lw=1.8, ms=5, label="Implicit AVL — $O(\\log n)$")
    ax.plot(x, w2["std_ft"], ":^", color=c_sft, lw=1.8, ms=5, label="Std. Finger Tree — $\\Theta(n)$")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.set_title("(b) Interior Range Update $[n/4, 3n/4)$")
    ax.set_xlabel("Sequence size $n$")
    ax.set_ylabel("Time per op ($\\mu$s, log scale)")
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(frameon=False, loc="upper left")

    # Panel C: Asymmetric concat(k=8, n)
    ax = axes[1, 0]
    ax.plot(x, w3["apft"], "-o", color=c_apft, lw=2.0, ms=5, label="APFT (Ours) — $O(\\log k) = O(1)$")
    ax.plot(x, w3["avl"], "--s", color=c_avl, lw=1.8, ms=5, label="Implicit AVL — $\\Theta(\\log n)$")
    ax.set_xscale("log", base=2)
    ax.set_title("(c) Asymmetric Concatenation ($k = 8$ onto $n$)")
    ax.set_xlabel("Larger sequence size $n$")
    ax.set_ylabel("Time per op ($\\mu$s)")
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(frameon=False, loc="upper left")

    # Panel D: Endpoint-localized range assign [0, 16)
    ax = axes[1, 1]
    ax.plot(x, w4["apft"], "-o", color=c_apft, lw=2.0, ms=5, label="APFT (Ours) — $O(\\log k) = O(1)$")
    ax.plot(x, w4["avl"], "--s", color=c_avl, lw=1.8, ms=5, label="Implicit AVL — $\\Theta(\\log n)$")
    ax.set_xscale("log", base=2)
    ax.set_title("(d) Prefix Range Assignment $[0, 16)$")
    ax.set_xlabel("Sequence size $n$")
    ax.set_ylabel("Time per op ($\\mu$s)")
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(frameon=False, loc="center right")

    fig.tight_layout(pad=1.4)
    fig.savefig("fig_benchmarks.pdf", bbox_inches="tight")
    fig.savefig("fig_benchmarks.png", dpi=200, bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    ns = [128, 512, 2048, 8192, 32768]
    print("Running Workload 1: Sliding-window deque...")
    w1 = bench_deque_sliding_window(ns)
    print("Running Workload 2: Large interior range update...")
    w2 = bench_large_range_update(ns)
    print("Running Workload 3: Asymmetric concat (k=8)...")
    w3 = bench_asymmetric_concat(ns)
    print("Running Workload 4: Endpoint-localized range assign [0, 16)...")
    w4 = bench_endpoint_localized_range(ns)
    print("Running Workload 5: Adversarial branching persistence...")
    w5 = bench_branching_persistence()

    results = {"ns": ns, "w1_deque": w1, "w2_large_range": w2, "w3_asym_concat": w3, "w4_prefix_range": w4, "w5_branching": w5}
    with open("benchmark_results.json", "w") as f:
        json.dump(results, f, indent=2)
    make_figure(ns, w1, w2, w3, w4)
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
