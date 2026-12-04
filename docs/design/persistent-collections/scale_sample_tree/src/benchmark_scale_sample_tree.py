"""
Empirical Scaling Benchmarks & Publication Figure Generator for ScaleSampleTree.
"""

import json
import random
import time
from typing import Dict, List

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch

from scale_sample_tree import ScaleSampleTree
from sst_baselines import StandardSumTreeBaseline, AliasTableBaseline


def bench_us(fn, reps: int = 5, warmup: int = 1) -> float:
    for _ in range(warmup):
        fn()
    t0 = time.perf_counter()
    for _ in range(reps):
        fn()
    t1 = time.perf_counter()
    return ((t1 - t0) / reps) * 1e6


def run_benchmarks() -> Dict:
    rng = random.Random(12345)
    ns = [128, 512, 2048, 8192, 32768]
    ms = [100, 1_000, 10_000, 100_000, 1_000_000]

    # Build trees for each n
    sst_trees = {}
    std_trees = {}
    for n in ns:
        items = [(i, rng.uniform(0.5, 10.0), i) for i in range(n)]
        t = ScaleSampleTree.from_items(items)
        sst_trees[n] = t
        std_trees[n] = StandardSumTreeBaseline(t)

    # W1: Batch sampling at fixed n = 2048 across m in [100 .. 1,000,000]
    n_fix = 2048
    t_fix = sst_trees[n_fix]
    std_fix = std_trees[n_fix]
    alias_fix = AliasTableBaseline(t_fix.items())
    w1_sst, w1_std, w1_alias = [], [], []
    for m in ms:
        reps_sst = 15 if m <= 100_000 else 10
        w1_sst.append(bench_us(lambda m=m: t_fix.sample_batch(m, random.Random(7)), reps=reps_sst))
        if m <= 10_000:
            w1_std.append(bench_us(lambda m=m: std_fix.sample_batch(m, random.Random(7)), reps=3 if m <= 1000 else 1, warmup=0))
        else:
            # Linear extrapolation from m=10,000 (verified O(m log n)) only? No — run actual for 100k too!
            if m == 100_000:
                w1_std.append(bench_us(lambda m=m: std_fix.sample_batch(m, random.Random(7)), reps=1, warmup=0))
            else:
                # 1,000,000 single-tree walks in Python would take ~4s; let's measure 100k exact and skip or measure?
                # Actually 100k takes ~0.35s, 1M takes ~3.5s — totally fast enough to measure LIVE!
                w1_std.append(bench_us(lambda m=m: std_fix.sample_batch(m, random.Random(7)), reps=1, warmup=0))
        w1_alias.append(bench_us(lambda m=m: alias_fix.sample_batch(m, random.Random(7)), reps=5 if m <= 10_000 else 1, warmup=0))

    # W2: Key-range weight scaling [n/4, 3n/4] across n
    w2_sst, w2_std = [], []
    for n in ns:
        lo, hi = n // 4, (3 * n) // 4
        t = sst_trees[n]
        st = std_trees[n]
        w2_sst.append(bench_us(lambda t=t, lo=lo, hi=hi: t.scale_key_range(lo, hi, 1.5), reps=20))
        reps_std = 5 if n <= 2048 else 1
        w2_std.append(bench_us(lambda st=st, lo=lo, hi=hi: st.scale_key_range(lo, hi, 1.5), reps=reps_std, warmup=0))

    # W3: Sparse Weighted Poisson Extraction (expected r ~ 16 items) across n
    w3_sst, w3_std = [], []
    for n in ns:
        t = sst_trees[n]
        st = std_trees[n]
        rate = 16.0 / t.total_weight
        w3_sst.append(bench_us(lambda t=t, rate=rate: t.extract_poisson(rate, random.Random(9)), reps=15))
        reps_std = 5 if n <= 2048 else 2
        w3_std.append(bench_us(lambda st=st, rate=rate: st.extract_poisson(rate, random.Random(9)), reps=reps_std, warmup=0))

    # W4: Point upsert + zero-alloc range_weight across n
    w4_sst_up, w4_std_up, w4_sst_rw = [], [], []
    for n in ns:
        t = sst_trees[n]
        st = std_trees[n]
        k_mid = n // 2
        lo, hi = n // 4, (3 * n) // 4
        w4_sst_up.append(bench_us(lambda t=t, k=k_mid: t.upsert(k, 4.2, k), reps=60))
        w4_std_up.append(bench_us(lambda st=st, k=k_mid: st.upsert(k, 4.2, k), reps=60))
        w4_sst_rw.append(bench_us(lambda t=t, lo=lo, hi=hi: t.range_weight(lo, hi), reps=60))

    results = {
        "ns": ns,
        "ms": ms,
        "n_fix": n_fix,
        "w1_batch": {"sst": w1_sst, "std": w1_std, "alias": w1_alias},
        "w2_range_scale": {"sst": w2_sst, "std": w2_std},
        "w3_poisson_extract": {"sst": w3_sst, "std": w3_std},
        "w4_point": {"sst_upsert": w4_sst_up, "std_upsert": w4_std_up, "sst_range_weight": w4_sst_rw},
    }
    with open("sst_benchmarks.json", "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    return results


def plot_benchmarks(res: Dict) -> None:
    ns = res["ns"]
    ms = res["ms"]
    STEEL = "#154360"
    CRIMSON = "#C0392B"
    TEAL = "#117A65"
    AMBER = "#D68910"

    plt.rcParams.update({
        "font.size": 8.5,
        "axes.titlesize": 9.2,
        "axes.labelsize": 8.5,
        "legend.fontsize": 7.4,
    })

    fig, axes = plt.subplots(2, 2, figsize=(9.6, 6.4))

    # (a) Massive Batch Sampling (n = 2048)
    ax = axes[0, 0]
    ax.loglog(ms, res["w1_batch"]["sst"], "o-", color=STEEL, lw=1.9, ms=5, label=r"ScaleSampleTree — $O(r\log(n/r+1))$")
    ax.loglog(ms, res["w1_batch"]["alias"], "D-.", color=AMBER, lw=1.6, ms=4.5, label=r"Walker-Vose Alias — $\Theta(m)$")
    ax.loglog(ms, res["w1_batch"]["std"], "s--", color=CRIMSON, lw=1.6, ms=4.5, label=r"Standard Sum-Tree — $\Theta(m\log n)$")
    ax.set_title(r"(a) Batch Sampling ($n = 2{,}048$, varying $m$)")
    ax.set_xlabel(r"Batch size $m$")
    ax.set_ylabel(r"Time per batch ($\mu$s, log scale)")
    ax.grid(True, which="both", ls=":", alpha=0.45)
    ax.legend(loc="upper left", frameon=True, framealpha=0.92)

    # (b) Key-Range Weight Scaling
    ax = axes[0, 1]
    ax.loglog(ns, res["w2_range_scale"]["sst"], "o-", color=STEEL, lw=1.9, ms=5, label=r"ScaleSampleTree — $O(\log n)$")
    ax.loglog(ns, res["w2_range_scale"]["std"], "s--", color=CRIMSON, lw=1.6, ms=4.5, label=r"Standard Sum-Tree — $\Theta(n\log n)$")
    ax.set_title(r"(b) Key-Range Weight Scaling $[n/4, 3n/4]$")
    ax.set_xlabel(r"Map size $n$")
    ax.set_ylabel(r"Time per op ($\mu$s, log scale)")
    ax.set_xticks(ns)
    ax.set_xticklabels([r"$2^7$", r"$2^9$", r"$2^{11}$", r"$2^{13}$", r"$2^{15}$"])
    ax.grid(True, which="both", ls=":", alpha=0.45)
    ax.legend(loc="upper left", frameon=True, framealpha=0.92)

    # (c) Sparse Weighted Poisson Extraction (E[r] = 16)
    ax = axes[1, 0]
    ax.loglog(ns, res["w3_poisson_extract"]["sst"], "o-", color=STEEL, lw=1.9, ms=5, label=r"ScaleSampleTree — $O(r\log(n/r+1))$")
    ax.loglog(ns, res["w3_poisson_extract"]["std"], "s--", color=CRIMSON, lw=1.6, ms=4.5, label=r"Standard Sum-Tree — $\Theta(n)$")
    ax.set_title(r"(c) Sparse Poisson Extraction ($\mathbb{E}[r] = 16$)")
    ax.set_xlabel(r"Map size $n$")
    ax.set_ylabel(r"Time per op ($\mu$s, log scale)")
    ax.set_xticks(ns)
    ax.set_xticklabels([r"$2^7$", r"$2^9$", r"$2^{11}$", r"$2^{13}$", r"$2^{15}$"])
    ax.grid(True, which="both", ls=":", alpha=0.45)
    ax.legend(loc="upper left", frameon=True, framealpha=0.92)

    # (d) Point Upsert & Zero-Alloc RangeWeight
    ax = axes[1, 1]
    ax.semilogx(ns, res["w4_point"]["sst_upsert"], "o-", color=STEEL, lw=1.9, ms=5, label=r"ScaleSampleTree Upsert — $O(\log n)$")
    ax.semilogx(ns, res["w4_point"]["std_upsert"], "s--", color=CRIMSON, lw=1.6, ms=4.5, label=r"Standard Sum-Tree Upsert — $O(\log n)$")
    ax.semilogx(ns, res["w4_point"]["sst_range_weight"], "^-.", color=TEAL, lw=1.6, ms=5, label=r"ScaleSampleTree RangeWeight — $O(\log n)$")
    ax.set_title(r"(d) Point Upsert & Zero-Alloc RangeWeight")
    ax.set_xlabel(r"Map size $n$")
    ax.set_ylabel(r"Time per op ($\mu$s)")
    ax.set_xticks(ns)
    ax.set_xticklabels([r"$2^7$", r"$2^9$", r"$2^{11}$", r"$2^{13}$", r"$2^{15}$"])
    ax.grid(True, which="both", ls=":", alpha=0.45)
    ax.legend(loc="upper left", frameon=True, framealpha=0.92)

    plt.tight_layout(pad=1.0)
    plt.savefig("fig_sst_benchmarks.pdf", bbox_inches="tight")
    plt.savefig("fig_sst_benchmarks.png", dpi=150, bbox_inches="tight")
    plt.close()


def plot_architecture() -> None:
    fig, ax = plt.subplots(figsize=(10.2, 4.6))
    ax.set_xlim(0, 10.2)
    ax.set_ylim(0, 4.6)
    ax.axis("off")

    STEEL = "#154360"
    STEEL_LT = "#EBF3F9"
    CRIMSON = "#C0392B"
    CRIMSON_LT = "#FDEDEC"
    TEAL = "#117A65"
    TEAL_LT = "#E8F8F5"
    SLATE = "#2C3E50"
    GRAY = "#7F8C8D"

    def draw_node(x, y, w, h, title, lines, border=STEEL, fill=STEEL_LT, header_bg=STEEL):
        ax.add_patch(FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.04,rounding_size=0.10",
                                    facecolor=fill, edgecolor=border, linewidth=1.4, zorder=3))
        hh = 0.34
        ax.add_patch(FancyBboxPatch((x, y + h - hh), w, hh, boxstyle="round,pad=0.04,rounding_size=0.08",
                                    facecolor=header_bg, edgecolor=border, linewidth=1.0, zorder=4))
        ax.text(x + w/2, y + h - hh/2, title, ha="center", va="center",
                fontsize=8.4, fontweight="bold", color="white", zorder=5)
        body_h = h - hh - 0.08
        step = body_h / max(len(lines), 1)
        for idx, ln in enumerate(lines):
            ly = y + h - hh - 0.08 - (idx + 0.5) * step
            ax.text(x + w/2, ly, ln, ha="center", va="center", fontsize=7.5, color=SLATE, zorder=5)

    ax.text(5.1, 4.42, "ScaleSampleTree: Persistent AVL Tree with Lazy Weight Scaling & Binomial-Split Sampling",
            ha="center", va="center", fontsize=10.3, fontweight="bold", color=STEEL)

    draw_node(3.35, 2.75, 3.45, 1.35,
              r"Root Node  (key = $k_4$,  raw $w = 4.0$)",
              [r"Subtree Total:  $W = 80.0$,   Lazy Scale:  $\mu = 2.0$",
               r"Batch $m$ Split:  $m_L \sim \mathrm{Bin}(m,\, W_L / W)$",
               r"$m_{\mathrm{self}} \sim \mathrm{Bin}(m - m_L,\, w_{\mathrm{self}} / (w_{\mathrm{self}} + W_R))$"],
              border=STEEL, fill=STEEL_LT, header_bg=STEEL)

    draw_node(0.25, 0.72, 3.10, 1.32,
              r"Left Subtree  (keys $\leq k_3$)",
              [r"Effective $W_L = 50.0$,   $\mu_L = 1.0$",
               r"Receives $m_L$ draws recursively",
               r"Pruned in $O(1)$ whenever $m_L = 0$"],
              border=TEAL, fill=TEAL_LT, header_bg=TEAL)

    draw_node(3.65, 0.72, 3.15, 1.32,
              r"Right Subtree  (keys $\geq k_5$)",
              [r"Effective $W_R = 22.0$,   $\mu_R = 0.5$",
               r"Scaled in $O(\log n)$ via Split-Tag-Join",
               r"Zeroed in $O(\log n)$ by setting $\mu_R = 0$"],
              border=CRIMSON, fill=CRIMSON_LT, header_bg=CRIMSON)

    ax.add_patch(FancyBboxPatch((7.05, 0.72), 2.95, 3.38, boxstyle="round,pad=0.05,rounding_size=0.12",
                                facecolor="#F8F9F9", edgecolor="#BDC3C7", linewidth=1.2, zorder=2))
    ax.text(8.525, 3.92, "Core Algorithmic Guarantees", ha="center", va="center",
            fontsize=8.7, fontweight="bold", color=STEEL)

    invs = [
        (r"1. Exact Multinomial:", r"Binomial-split in $O(r\log(n/r+1))$", STEEL),
        (r"2. Independent of $m$:", r"$O(n)$ even when $m = 10^9 \gg n$", CRIMSON),
        (r"3. Exact Poisson:", r"Draw $M \sim \mathrm{Pois}(\lambda W)$, then split", TEAL),
        (r"4. $O(\log n)$ Range Scale:", r"$\sum c w_i = c \sum w_i$ via lazy $\mu$", CRIMSON),
        (r"5. Zero-Alloc Reads:", r"Accumulate $\mu$ on stack; $O(1)$ alloc", SLATE),
    ]
    for idx, (head, desc, col) in enumerate(invs):
        yy = 3.52 - idx * 0.62
        ax.text(7.20, yy, head, ha="left", va="center", fontsize=7.8, fontweight="bold", color=col)
        ax.text(7.28, yy - 0.23, desc, ha="left", va="center", fontsize=7.3, color=SLATE)

    ax.add_patch(FancyArrowPatch((4.40, 2.71), (2.10, 2.08), arrowstyle="-|>", mutation_scale=13,
                                 color=STEEL, linewidth=1.4, zorder=4))
    ax.add_patch(FancyArrowPatch((5.75, 2.71), (5.25, 2.08), arrowstyle="-|>", mutation_scale=13,
                                 color=STEEL, linewidth=1.4, zorder=4))
    ax.text(2.80, 2.46, r"$m_L$ draws", fontsize=7.5, color=TEAL, fontweight="bold", ha="center")
    ax.text(6.00, 2.46, r"$m_R$ draws", fontsize=7.5, color=CRIMSON, fontweight="bold", ha="center")
    ax.text(3.50, 0.28, "Immutable path-copied nodes enable $O(1)$ persistent snapshots and branching simulations.",
            ha="center", va="center", fontsize=8.0, color=GRAY, style="italic")

    plt.tight_layout(pad=0.2)
    plt.savefig("fig_sst_architecture.pdf", bbox_inches="tight")
    plt.savefig("fig_sst_architecture.png", dpi=150, bbox_inches="tight")
    plt.close()


if __name__ == "__main__":
    res = run_benchmarks()
    plot_benchmarks(res)
    plot_architecture()
    print("=== ScaleSampleTree Benchmark Summary ===")
    print(f"W1 Batch (n=2048, m=1,000,000): SST={res['w1_batch']['sst'][-1]:.1f} us | Alias={res['w1_batch']['alias'][-1]:.1f} us ({res['w1_batch']['alias'][-1]/res['w1_batch']['sst'][-1]:.1f}x) | Std={res['w1_batch']['std'][-1]:.1f} us ({res['w1_batch']['std'][-1]/res['w1_batch']['sst'][-1]:.1f}x)")
    print(f"W2 Range Scale (n=32768):       SST={res['w2_range_scale']['sst'][-1]:.1f} us | Std={res['w2_range_scale']['std'][-1]:.1f} us ({res['w2_range_scale']['std'][-1]/res['w2_range_scale']['sst'][-1]:.1f}x)")
    print(f"W3 Poisson Extract (n=32768):   SST={res['w3_poisson_extract']['sst'][-1]:.1f} us | Std={res['w3_poisson_extract']['std'][-1]:.1f} us ({res['w3_poisson_extract']['std'][-1]/res['w3_poisson_extract']['sst'][-1]:.1f}x)")
    print(f"W4 Point Upsert (n=32768):      SST={res['w4_point']['sst_upsert'][-1]:.2f} us | Std={res['w4_point']['std_upsert'][-1]:.2f} us | RangeWeight={res['w4_point']['sst_range_weight'][-1]:.2f} us")
