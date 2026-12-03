"""Empirical scaling benchmarks for ContentDefinedFingerprintRope (CDFR)
against StandardPersistentRopeBaseline (persistent AVL rope without CDC/fingerprints).

Generates:
  - cdfr_benchmarks.json
  - fig_cdfr_benchmarks.pdf / .png
"""

from __future__ import annotations

import json
import random
import time
from typing import List

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from cdfr import ContentDefinedFingerprintRope
from cdfr_baselines import StandardPersistentRopeBaseline


def run_benchmarks() -> dict:
    ns = [256, 1024, 4096, 16384, 65536]
    rng = random.Random(2026)
    alpha = "abcdefghijklmnopqrstuvwxyz0123456789 \n"

    w1_eq = {"cdfr": [], "rope": []}
    w2_cmp = {"cdfr": [], "rope": []}
    w3_sub = {"cdfr": [], "rope": []}
    w4_diff = {"cdfr_diff": [], "rope_scan": [], "cdfr_edit": [], "rope_edit": []}

    for n in ns:
        s = "".join(rng.choice(alpha) for _ in range(n))
        # Build two ropes with DIFFERENT split histories for shape-independent equality!
        c1 = ContentDefinedFingerprintRope.from_str(s)
        c2 = ContentDefinedFingerprintRope.from_str(s[: n // 3]).concat(
            ContentDefinedFingerprintRope.from_str(s[n // 3 :])
        )
        r1 = StandardPersistentRopeBaseline.from_str(s)
        r2 = StandardPersistentRopeBaseline.from_str(s[: n // 3]).concat(
            StandardPersistentRopeBaseline.from_str(s[n // 3 :])
        )

        # Build versions differing at index n - 5 for worst-case lexicographical compare
        c_diff_end = c1.delete(n - 5, n - 4).insert(n - 5, "Z")
        r_diff_end = r1.delete(n - 5, n - 4).insert(n - 5, "Z")

        # Build shift-invariant diff target: prepend at 0 (shifts all n indices!) + edit at n//2
        c_shifted = c1.insert(0, "PREFIX:").insert(n // 2 + 7, "[EDIT]")
        r_shifted = r1.insert(0, "PREFIX:").insert(n // 2 + 7, "[EDIT]")

        # Workload 1: equals(R1, R2)
        reps_c = 5000
        t0 = time.perf_counter()
        for _ in range(reps_c):
            assert c1.equals(c2)
        w1_eq["cdfr"].append((time.perf_counter() - t0) / reps_c * 1e6)

        reps_r = 100 if n <= 4096 else (20 if n <= 16384 else 6)
        t0 = time.perf_counter()
        for _ in range(reps_r):
            assert r1.equals(r2)
        w1_eq["rope"].append((time.perf_counter() - t0) / reps_r * 1e6)

        # Workload 2: compare(R1, R_diff_end)
        reps_c2 = 1000
        t0 = time.perf_counter()
        for _ in range(reps_c2):
            _ = c1.compare(c_diff_end)
        w2_cmp["cdfr"].append((time.perf_counter() - t0) / reps_c2 * 1e6)

        t0 = time.perf_counter()
        for _ in range(reps_r):
            _ = r1.compare(r_diff_end)
        w2_cmp["rope"].append((time.perf_counter() - t0) / reps_r * 1e6)

        # Workload 3: substring_equals on length n//2
        half = n // 2
        reps_c3 = 1000
        t0 = time.perf_counter()
        for _ in range(reps_c3):
            assert c1.substring_equals(n // 4, c2, n // 4, half)
        w3_sub["cdfr"].append((time.perf_counter() - t0) / reps_c3 * 1e6)

        t0 = time.perf_counter()
        for _ in range(reps_r):
            assert r1.substring_equals(n // 4, r2, n // 4, half)
        w3_sub["rope"].append((time.perf_counter() - t0) / reps_r * 1e6)

        # Workload 4: shift-invariant content_diff vs full scan + persistent insert/delete
        reps_d = 300
        t0 = time.perf_counter()
        for _ in range(reps_d):
            _ = c1.content_diff(c_shifted)
        w4_diff["cdfr_diff"].append((time.perf_counter() - t0) / reps_d * 1e6)

        # Baseline full materialization / linear scan comparison
        t0 = time.perf_counter()
        for _ in range(reps_r):
            s_a = r1.to_str()
            s_b = r_shifted.to_str()
            _ = (s_a == s_b)
        w4_diff["rope_scan"].append((time.perf_counter() - t0) / reps_r * 1e6)

        reps_e = 200
        t0 = time.perf_counter()
        for k in range(reps_e):
            pos = (k * 97) % n
            _ = c1.insert(pos, "x").delete(pos, pos + 1)
        w4_diff["cdfr_edit"].append((time.perf_counter() - t0) / (2 * reps_e) * 1e6)

        t0 = time.perf_counter()
        for k in range(reps_e):
            pos = (k * 97) % n
            _ = r1.insert(pos, "x").delete(pos, pos + 1)
        w4_diff["rope_edit"].append((time.perf_counter() - t0) / (2 * reps_e) * 1e6)

    return {
        "ns": ns,
        "w1_eq": w1_eq,
        "w2_cmp": w2_cmp,
        "w3_sub": w3_sub,
        "w4_diff": w4_diff,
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

    c_cdfr = "#4A235A"   # deep plum/indigo
    c_rope = "#B9770E"   # warm ochre/amber
    c_alt = "#1B4F72"    # deep navy

    x = np.array(res["ns"])
    fig, axes = plt.subplots(2, 2, figsize=(9.2, 6.2), dpi=300)

    # Panel (a): Equality
    ax = axes[0, 0]
    ax.plot(x, res["w1_eq"]["cdfr"], "-o", color=c_cdfr, lw=2.0, ms=5, label="CDFR (Ours) — $O(1)$")
    ax.plot(x, res["w1_eq"]["rope"], "--s", color=c_rope, lw=1.8, ms=5, label="Standard Rope — $\\Theta(n)$")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.set_title("(a) Shape-Independent Equality $\\mathrm{equals}(R_1, R_2)$")
    ax.set_xlabel("Document length $n$ (chars)")
    ax.set_ylabel("Time per op ($\\mu$s, log scale)")
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(frameon=False, loc="upper left")

    # Panel (b): Lexicographical Compare
    ax = axes[0, 1]
    ax.plot(x, res["w2_cmp"]["cdfr"], "-o", color=c_cdfr, lw=2.0, ms=5, label="CDFR (Ours) — $O(\\log n)$ exp.")
    ax.plot(x, res["w2_cmp"]["rope"], "--s", color=c_rope, lw=1.8, ms=5, label="Standard Rope — $\\Theta(n)$")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.set_title("(b) Lexicographical Compare (Diff Near End)")
    ax.set_xlabel("Document length $n$ (chars)")
    ax.set_ylabel("Time per op ($\\mu$s, log scale)")
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(frameon=False, loc="upper left")

    # Panel (c): Substring Equality (len = n/2)
    ax = axes[1, 0]
    ax.plot(x, res["w3_sub"]["cdfr"], "-o", color=c_cdfr, lw=2.0, ms=5, label="CDFR (Ours) — $O(\\log n)$")
    ax.plot(x, res["w3_sub"]["rope"], "--s", color=c_rope, lw=1.8, ms=5, label="Standard Rope — $\\Theta(n)$")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.set_title("(c) Substring Equality (Length $n/2$)")
    ax.set_xlabel("Document length $n$ (chars)")
    ax.set_ylabel("Time per op ($\\mu$s, log scale)")
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(frameon=False, loc="upper left")

    # Panel (d): Shift-Invariant Diff & Persistent Edit
    ax = axes[1, 1]
    ax.plot(x, res["w4_diff"]["cdfr_diff"], "-o", color=c_cdfr, lw=2.0, ms=5, label="CDFR Shift-Inv. Diff — $O(d\\log n)$")
    ax.plot(x, res["w4_diff"]["rope_scan"], "--s", color=c_rope, lw=1.8, ms=5, label="Standard Rope Scan — $\\Theta(n)$")
    ax.plot(x, res["w4_diff"]["cdfr_edit"], "-^", color=c_alt, lw=1.6, ms=4.5, label="CDFR Edit — $O(\\log n)$")
    ax.plot(x, res["w4_diff"]["rope_edit"], ":d", color="#1E8449", lw=1.6, ms=4.5, label="Standard Rope Edit — $O(\\log n)$")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.set_ylim(5, 2e5)
    ax.set_title("(d) Shift-Invariant Diff & Persistent Edits")
    ax.set_xlabel("Document length $n$ (chars)")
    ax.set_ylabel("Time per op ($\\mu$s, log scale)")
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(frameon=False, loc="upper left", fontsize=7.6)

    fig.tight_layout(pad=1.4)
    fig.savefig("fig_cdfr_benchmarks.pdf", bbox_inches="tight")
    fig.savefig("fig_cdfr_benchmarks.png", dpi=200, bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    res = run_benchmarks()
    with open("cdfr_benchmarks.json", "w") as f:
        json.dump(res, f, indent=2)
    make_figure(res)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
