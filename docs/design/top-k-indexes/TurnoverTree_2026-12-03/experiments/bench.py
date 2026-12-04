"""Reproducible structural counts; timings are secondary, platform dependent.

Run from the artifact root: python3 experiments/bench.py
Produces CSV/JSON tables plus two vector PDF figures used by the paper.
Only matplotlib is needed for figures; --no-plot uses the standard library.
"""
import argparse
import csv
import gc
import json
import math
import platform
import sys
import time
from dataclasses import asdict
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from turnovertree import TurnoverTree


def record(v, lo, hi, a, b, backend, scenario):
    start = time.perf_counter()
    z = v.affine(lo, hi, a, b, backend)
    elapsed = time.perf_counter()-start
    row = {"scenario": scenario, "n": v.n, "k": v.k,
           "range_length": hi-lo, "backend": backend,
           "turnover": len(z.entered), "seconds": elapsed,
           **asdict(z.work)}
    row["allocated_records"] = z.work.nodes + z.work.views
    assert len(z.entered) == len(z.left)
    return row


def expected_group_count(m, k, ratio):
    """Exact rational two-cohort PL expectation; each group contains m items.

    Each A weight is ratio, each B weight is 1. No Monte Carlo sampling.
    """
    ratio = Q(ratio)
    state = {0: Q(1)}
    for j in range(k):
        new = {}
        for r, prob in state.items():
            a, b = (m-r)*ratio, Q(m-(j-r))
            if a:
                new[r+1] = new.get(r+1, Q(0))+prob*a/(a+b)
            if b:
                new[r] = new.get(r, Q(0))+prob*b/(a+b)
        state = new
    assert sum(state.values()) == 1
    return sum(r*p for r, p in state.items())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--no-plot", action="store_true")
    args = parser.parse_args()
    results = ROOT / "results"
    results.mkdir(exist_ok=True)
    rows = []
    for exponent in (8, 10, 12, 14, 16):
        n = 1 << exponent
        v = TurnoverTree.build(list(range(n)), n//2)
        for backend in ("swap", "batch"):
            rows.append(record(v, n//4+1, 3*n//4-1, 1, Q(-1, 2), backend, "no_turnover"))
            rows.append(record(v, n//2, n, 1, -2, backend, "one_exchange"))
        del v
        gc.collect()
    n = 1 << 15
    v = TurnoverTree.build(list(range(n)), n//2)
    for c in (1, 4, 16, 64, 256, 1024, 4096, 16384):
        for backend in ("swap", "batch"):
            row = record(v, n//2, n, 1, -2*c, backend, "turnover_sweep")
            assert row["turnover"] == c
            rows.append(row)
    # Repeated forks from one old root have the same per-operation counters.
    replay = [record(v, n//2, n, 1, -2, "swap", "replayed_branch") for _ in range(20)]
    assert len({r["allocated_records"] for r in replay}) == 1
    with (results / "operation_counts.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)

    sensitivity = []
    # gamma is a perfect square, so both the universal bound and expectations
    # are computed with exact rational arithmetic before display conversion.
    for root_gamma in (2, 3, 4):
        gamma, k = root_gamma**2, 16
        bound = k*Q(root_gamma-1, root_gamma+1)
        for m in (16, 32, 64, 128, 512, 2048):
            before = expected_group_count(m, k, Q(1, root_gamma))
            after = expected_group_count(m, k, Q(root_gamma))
            churn = after-before
            assert churn <= bound
            sensitivity.append({"n": 2*m, "k": k, "gamma": gamma,
                                "expected_churn": float(churn),
                                "sharp_bound": float(bound),
                                "ratio_to_bound": float(churn/bound)})
    with (results / "sampling_sensitivity.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(sensitivity[0]))
        writer.writeheader()
        writer.writerows(sensitivity)
    meta = {"python": sys.version, "platform": platform.platform(),
            "operation_rows": len(rows), "sampling_rows": len(sensitivity),
            "branch_replays": len(replay),
            "branch_allocation_records": replay[0]["allocated_records"],
            "timing_scope": "one update; excludes construction and diagnostics",
            "batch_backend": "ordinary heapq; NOT the linear heap-selection theorem backend",
            "sampling_calculation": "exact rational two-cohort Plackett-Luce dynamic programming"}
    (results / "experiment_metadata.json").write_text(json.dumps(meta, indent=2)+"\n")

    if not args.no_plot:
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
        plt.rcParams.update({"font.size": 10, "axes.spines.top": False,
                             "axes.spines.right": False, "pdf.fonttype": 42})
        fig, axes = plt.subplots(1, 2, figsize=(10.4, 3.5))
        for scenario, marker, label in [("no_turnover", "o", "No membership changes"),
                                         ("one_exchange", "s", "One exchange")]:
            group = [r for r in rows if r["scenario"] == scenario and r["backend"] == "swap"]
            axes[0].plot([r["n"] for r in group], [r["allocated_records"] for r in group],
                         marker=marker, label=label)
        axes[0].set_xscale("log", base=2)
        axes[0].set_xlabel("Universe size n")
        axes[0].set_ylabel("New node + projection records")
        axes[0].set_title("Large interval, small turnover (swap backend)")
        axes[0].legend(fontsize=8)
        for backend, marker, label in [("swap", "o", "Repeated swaps"),
                                        ("batch", "s", "Batch boundary repair (heapq)")]:
            group = [r for r in rows if r["scenario"] == "turnover_sweep" and r["backend"] == backend]
            axes[1].plot([r["turnover"] for r in group], [r["allocated_records"] for r in group],
                         marker=marker, label=label)
        axes[1].set_xscale("log", base=2)
        axes[1].set_yscale("log", base=2)
        axes[1].set_xlabel("Membership exchanges c, with n = 32,768")
        axes[1].set_ylabel("New node + projection records")
        axes[1].set_title("Batching reduces path-copy allocation")
        axes[1].legend(fontsize=8)
        fig.tight_layout()
        fig.savefig(results / "allocation_counts.pdf", bbox_inches="tight")
        fig.savefig(results / "allocation_counts.png", dpi=160, bbox_inches="tight")
        plt.close(fig)

        fig, ax = plt.subplots(figsize=(6.8, 3.4))
        for gamma in (4, 9, 16):
            group = [r for r in sensitivity if r["gamma"] == gamma]
            ax.plot([r["n"] for r in group], [r["ratio_to_bound"] for r in group],
                    "o-", label=f"Multiplier {gamma}")
        ax.axhline(1, color="black", linewidth=1, linestyle="--", label="Sharp universal bound")
        ax.set_xscale("log", base=2)
        ax.set_xlabel("Population size n, sample size k = 16")
        ax.set_ylabel("Exact expected churn / universal bound")
        ax.set_title("Diffuse populations approach the sharp bound")
        ax.legend(fontsize=8)
        fig.tight_layout()
        fig.savefig(results / "sharpness.pdf", bbox_inches="tight")
        fig.savefig(results / "sharpness.png", dpi=160, bbox_inches="tight")
        plt.close(fig)
    print(json.dumps({"operation_rows":len(rows), "sampling_rows":len(sensitivity),
                      "replay_allocation_records":replay[0]["allocated_records"]}))


if __name__ == "__main__":
    main()
