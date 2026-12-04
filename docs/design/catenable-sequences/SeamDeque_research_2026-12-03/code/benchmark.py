"""Reproduce operation counts, not wall-clock performance claims.

Run from any directory: python3 code/benchmark.py
The optional plotting step uses matplotlib; raw CSV/JSON need only Python.
"""

from __future__ import annotations

import argparse
import csv
import gc
import json
import random
from dataclasses import dataclass
from pathlib import Path

import finger_tree as ft
from seam_deque import SeamDeque


@dataclass(frozen=True, slots=True)
class Atom:
    value: int

    @property
    def weight(self) -> int:
        return 1

    def reversed(self) -> "Atom":
        return self


def write_csv(path: Path, rows: list[dict]) -> None:
    with path.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def fixed_piece_counts(max_power: int) -> list[dict]:
    rows = []
    for power in range(8, max_power + 1, 2):
        n = 1 << power
        atomic = ft.from_items(Atom(i) for i in range(n))
        # Force the input, outside the measured operation. Neither concat hides
        # recursion in a new suspension, so the output's root is already evaluated.
        for _ in ft.iter_items(atomic):
            pass
        q = SeamDeque.from_values(range(n), indexed=True)
        ft.reset_stats()
        joined_atomic = ft.concat(atomic, atomic)
        ac = ft.stats_snapshot()
        assert ft.total_weight(joined_atomic) == 2 * n
        q._default_arena.stats.reset_work()
        ft.reset_stats()
        joined = q.concat(q)
        sc = ft.stats_snapshot()
        assert len(joined) == 2 * n and joined.pieces == 2
        assert q._default_arena.stats.ancestor_queries == 0

        ft.reset_stats()
        found, offset = ft.locate_weight(atomic, n // 3)
        ai = ft.stats_snapshot()
        assert found.value == n // 3 and offset == 0
        q._default_arena.stats.reset_work()
        ft.reset_stats()
        assert q[n // 3] == n // 3
        si = ft.stats_snapshot()

        rows.append({
            "n": n, "input_pieces": q.pieces,
            "atomic_concat_tree_visits": ac["tree_visits"],
            "seam_concat_tree_visits": sc["tree_visits"],
            "atomic_concat_created_cells": ac["created_cells"],
            "seam_concat_created_cells": sc["created_cells"],
            "atomic_lookup_tree_visits": ai["tree_visits"],
            "seam_lookup_tree_visits": si["tree_visits"],
            "seam_lookup_ancestor_queries": q._default_arena.stats.ancestor_queries,
            "seam_lookup_indexed_hits": q._default_arena.stats.indexed_hits,
            "seam_lookup_ancestor_steps": q._default_arena.stats.ancestor_steps,
        })
        print(json.dumps(rows[-1]), flush=True)
        del atomic, joined_atomic, q, joined
        gc.collect()
    return rows


def ancestor_counts(max_power: int) -> list[dict]:
    rows = []
    for power in range(8, max_power + 1, 2):
        n = 1 << power
        q = SeamDeque.from_values(range(n), indexed=False)
        stats = q._default_arena.stats
        stats.reset_work()
        ft.reset_stats()
        a, b = q.split_at(n // 3)
        assert len(a) == n // 3 and len(b) == n - n // 3
        rows.append({"n": n, "pieces": q.pieces,
                     "ancestor_queries": stats.ancestor_queries,
                     "ancestor_steps": stats.ancestor_steps,
                     "outer_tree_visits": ft.stats_snapshot()["tree_visits"]})
    return rows


def fragmentation_counts(edits: int) -> list[dict]:
    rng = random.Random(20261203)
    q = SeamDeque.from_values(range(16384))
    rows = [{"edits": 0, "n": len(q), "pieces": q.pieces,
             "kappa": q.kappa, "proved_piece_ceiling": 1}]
    for t in range(1, edits + 1):
        a, b, c = sorted(rng.sample(range(1, len(q)), 3))
        first, tail = q.split_at(a)
        second, tail = tail.split_at(b - a)
        third, fourth = tail.split_at(c - b)
        # Four fragments used once, two of them exchanged. Optional reversal
        # leaves kappa unchanged before the three catenations.
        if t % 3 == 0:
            third = third.reverse()
        q = first.concat(third).concat(second).concat(fourth)
        assert len(q) == 16384 and q.kappa <= 3 * t and q.pieces <= 3 * t + 1
        if t & (t - 1) == 0 or t == edits:
            q.validate()
            rows.append({"edits": t, "n": len(q), "pieces": q.pieces,
                         "kappa": q.kappa, "proved_piece_ceiling": 3 * t + 1})
    return rows


def plot_results(out: Path, fixed: list[dict], edits: list[dict]) -> None:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                         "axes.spines.top": False, "axes.spines.right": False,
                         "pdf.fonttype": 42, "savefig.bbox": "tight"})
    fig, axes = plt.subplots(1, 2, figsize=(10.5, 3.8))
    n = [r["n"] for r in fixed]
    axes[0].plot(n, [r["atomic_concat_tree_visits"] for r in fixed], "o-",
                 color="#355c8b", label="Element-leaf finger tree")
    axes[0].plot(n, [r["seam_concat_tree_visits"] for r in fixed], "s-",
                 color="#c16b27", label="SeamDeque, one input piece")
    axes[0].set_xscale("log", base=2)
    axes[0].set_xlabel("Elements per operand")
    axes[0].set_ylabel("Tree inspections during catenation")
    axes[0].set_title("Fixed fragmentation; increasing length")
    axes[0].grid(axis="y", alpha=.2)
    axes[0].legend(loc="upper left", fontsize=8)
    t = [r["edits"] for r in edits[1:]]
    axes[1].plot(t, [r["pieces"] for r in edits[1:]], "o-", color="#355c8b", label="Observed pieces")
    axes[1].plot(t, [r["proved_piece_ceiling"] for r in edits[1:]], "--", color="#c16b27", label="Proved ceiling: 3t + 1")
    axes[1].set_xscale("log", base=2)
    axes[1].set_yscale("log", base=2)
    axes[1].set_xlabel("Four-fragment rearrangements")
    axes[1].set_ylabel("Piece count")
    axes[1].set_title("Fragmentation depends on edits")
    axes[1].grid(alpha=.2)
    axes[1].legend(fontsize=8)
    fig.tight_layout(w_pad=2.0)
    fig.savefig(out / "operation_counts.pdf")
    fig.savefig(out / "operation_counts.png", dpi=180)
    plt.close(fig)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-power", type=int, default=18)
    parser.add_argument("--edits", type=int, default=1024)
    parser.add_argument("--no-plots", action="store_true")
    args = parser.parse_args()
    out = Path(__file__).resolve().parents[1] / "results"
    out.mkdir(exist_ok=True)
    fixed = fixed_piece_counts(args.max_power)
    ancestor = ancestor_counts(args.max_power)
    edits = fragmentation_counts(args.edits)
    write_csv(out / "catenation_counts.csv", fixed)
    write_csv(out / "myers_counts.csv", ancestor)
    write_csv(out / "fragmentation_counts.csv", edits)
    summary = {"method": "deterministic structural counters; not timings",
               "input_state": "fully forced for catenation comparison",
               "seed": 20261203, "fixed_piece": fixed,
               "myers": ancestor, "fragmentation": edits}
    (out / "benchmark.json").write_text(json.dumps(summary, indent=2) + "\n")
    if not args.no_plots:
        plot_results(out, fixed, edits)
    print("RESULTS=" + str(out))


if __name__ == "__main__":
    main()

