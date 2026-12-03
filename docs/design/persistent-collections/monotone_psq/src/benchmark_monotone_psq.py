"""Empirical scaling benchmarks for MonotonePrioritySearchQueue (MonotonePSQ)
against StandardPSQBaseline (Durable7 PrioritySearchQueue / Hinze PSQ baseline).

Generates:
  - mpsq_benchmarks.json
  - fig_mpsq_benchmarks.pdf / .png
"""

from __future__ import annotations

import json
import random
import time

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from monotone_psq import AffineClampAction, MonotonePrioritySearchQueue
from mpsq_baselines import StandardPSQBaseline


def run_benchmarks() -> dict:
    ns = [128, 512, 2048, 8192, 32768]
    ops = AffineClampAction()
    rng = random.Random(2026)

    w1_all = {"mpsq": [], "std": []}
    w2_rng = {"mpsq": [], "std": []}
    w3_evict = {"mpsq": [], "std": []}
    w4_point = {"mpsq_up": [], "std_up": [], "mpsq_rmin": []}

    act_all = AffineClampAction.clamp(10.0, 900.0)
    act_rng = AffineClampAction.affine(0.5, 5.0)

    for n in ns:
        entries = [(i, rng.uniform(0.0, 1000.0), i) for i in range(n)]
        rng.shuffle(entries)
        mp = MonotonePrioritySearchQueue.from_entries(ops, entries)
        st = StandardPSQBaseline.from_entries(ops, entries)

        # Workload 1: Global transform_all (clamp/aging)
        reps_m = 5000
        t0 = time.perf_counter()
        for _ in range(reps_m):
            _ = mp.transform_all(act_all)
        w1_all["mpsq"].append((time.perf_counter() - t0) / reps_m * 1e6)

        reps_s = 10 if n <= 512 else (3 if n <= 2048 else 1)
        t0 = time.perf_counter()
        for _ in range(reps_s):
            _ = st.transform_all(act_all)
        w1_all["std"].append((time.perf_counter() - t0) / reps_s * 1e6)

        # Workload 2: Key-range priority transform [n//4, 3*n//4] (n/2 keys!)
        k1, k2 = n // 4, (3 * n) // 4
        reps_m2 = 500
        t0 = time.perf_counter()
        cur = mp
        for _ in range(reps_m2):
            cur = cur.transform_key_range(k1, k2, act_rng)
        w2_rng["mpsq"].append((time.perf_counter() - t0) / reps_m2 * 1e6)

        t0 = time.perf_counter()
        for _ in range(reps_s):
            _ = st.transform_key_range(k1, k2, act_rng)
        w2_rng["std"].append((time.perf_counter() - t0) / reps_s * 1e6)

        # Workload 3: Bulk threshold eviction extract_at_most(500.0) (~n/2 entries!)
        reps_e = 10 if n <= 2048 else (3 if n <= 8192 else 2)
        t0 = time.perf_counter()
        for _ in range(reps_e):
            ev1, _ = mp.extract_at_most(500.0)
        w3_evict["mpsq"].append((time.perf_counter() - t0) / reps_e * 1e6)

        t0 = time.perf_counter()
        for _ in range(reps_s):
            ev2, _ = st.extract_at_most(500.0)
        w3_evict["std"].append((time.perf_counter() - t0) / reps_s * 1e6)
        assert len(ev1) == len(ev2)

        # Workload 4: Point upsert + zero-alloc range_min
        reps_p = 500
        t0 = time.perf_counter()
        cur = mp
        for j in range(reps_p):
            cur = cur.upsert((j * 73) % n, float(j % 100), j)
        w4_point["mpsq_up"].append((time.perf_counter() - t0) / reps_p * 1e6)

        t0 = time.perf_counter()
        cur_s = st
        for j in range(reps_p):
            cur_s = cur_s.upsert((j * 73) % n, float(j % 100), j)
        w4_point["std_up"].append((time.perf_counter() - t0) / reps_p * 1e6)

        t0 = time.perf_counter()
        for _ in range(reps_p):
            _ = mp.range_min(k1, k2)
        w4_point["mpsq_rmin"].append((time.perf_counter() - t0) / reps_p * 1e6)

    return {
        "ns": ns,
        "w1_all": w1_all,
        "w2_rng": w2_rng,
        "w3_evict": w3_evict,
        "w4_point": w4_point,
    }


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

    c_mp = "#154360"    # steel blue
    c_st = "#C0392B"    # crimson
    c_alt = "#1E8449"   # green

    x = np.array(res["ns"])
    fig, axes = plt.subplots(2, 2, figsize=(9.2, 6.2), dpi=300)

    # Panel (a): transform_all
    ax = axes[0, 0]
    ax.plot(x, res["w1_all"]["mpsq"], "-o", color=c_mp, lw=2.0, ms=5, label="MonotonePSQ (Ours) — $O(1)$")
    ax.plot(x, res["w1_all"]["std"], "--s", color=c_st, lw=1.8, ms=5, label="Standard PSQ — $\\Theta(n \\log n)$")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.set_title("(a) Global Priority Clamp / Aging")
    ax.set_xlabel("Queue size $n$")
    ax.set_ylabel("Time per op ($\\mu$s, log scale)")
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(frameon=False, loc="upper left")

    # Panel (b): transform_key_range
    ax = axes[0, 1]
    ax.plot(x, res["w2_rng"]["mpsq"], "-o", color=c_mp, lw=2.0, ms=5, label="MonotonePSQ (Ours) — $O(\\log n)$")
    ax.plot(x, res["w2_rng"]["std"], "--s", color=c_st, lw=1.8, ms=5, label="Standard PSQ — $\\Theta(n \\log n)$")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.set_title("(b) Per-Tenant Key-Range Boost $[n/4, 3n/4]$")
    ax.set_xlabel("Queue size $n$")
    ax.set_ylabel("Time per op ($\\mu$s, log scale)")
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(frameon=False, loc="upper left")

    # Panel (c): Bulk threshold eviction extract_at_most (r = n/2)
    ax = axes[1, 0]
    ax.plot(x, res["w3_evict"]["mpsq"], "-o", color=c_mp, lw=2.0, ms=5, label="MonotonePSQ (Ours) — $O(r\\log(n/r+1)) = O(n)$")
    ax.plot(x, res["w3_evict"]["std"], "--s", color=c_st, lw=1.8, ms=5, label="Standard PSQ — $\\Theta(r \\log n)$")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.set_title("(c) Batch Expiration Eviction ($r \\approx n/2$)")
    ax.set_xlabel("Queue size $n$")
    ax.set_ylabel("Time per op ($\\mu$s, log scale)")
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(frameon=False, loc="upper left", fontsize=7.8)

    # Panel (d): Ordinary point operations
    ax = axes[1, 1]
    ax.plot(x, res["w4_point"]["mpsq_up"], "-o", color=c_mp, lw=2.0, ms=5, label="MonotonePSQ Upsert — $O(\\log n)$")
    ax.plot(x, res["w4_point"]["std_up"], "--s", color=c_st, lw=1.8, ms=5, label="Standard PSQ Upsert — $O(\\log n)$")
    ax.plot(x, res["w4_point"]["mpsq_rmin"], ":^", color=c_alt, lw=1.8, ms=5, label="MonotonePSQ RangeMin — $O(\\log n)$")
    ax.set_xscale("log", base=2)
    ax.set_title("(d) Point Upsert & Zero-Alloc RangeMin")
    ax.set_xlabel("Queue size $n$")
    ax.set_ylabel("Time per op ($\\mu$s)")
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(frameon=False, loc="upper left", fontsize=8.0)

    fig.tight_layout(pad=1.4)
    fig.savefig("fig_mpsq_benchmarks.pdf", bbox_inches="tight")
    fig.savefig("fig_mpsq_benchmarks.png", dpi=200, bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    res = run_benchmarks()
    with open("mpsq_benchmarks.json", "w") as f:
        json.dump(res, f, indent=2)
    make_figure(res)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
