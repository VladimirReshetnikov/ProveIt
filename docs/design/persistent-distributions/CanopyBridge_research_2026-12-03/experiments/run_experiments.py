#!/usr/bin/env python3
"""Reproduce exact CanopyBridge structural-count experiments.

Run from any directory::

    python3 experiments/run_experiments.py

Outputs are written to ``results/`` beside this script's project directory.
``--output DIR`` chooses a different destination. ``--quick`` uses smaller
instances for a smoke reproduction. Only the Python standard library is needed.

Every result is checked against an independent linear-time tree-cut oracle.
Counters measure structural visits and newly allocated cores, not elapsed time,
processor instructions, or a claimed wall-clock speedup. Exact-rational bit
complexity is outside the arithmetic-operation counts reported here.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import platform
import random
import sys
from dataclasses import asdict
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path
from typing import Any, Sequence

PROJECT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT / "src"))

from canopybridge import CanopyBridge, Distribution, QueryStats, TreeGeometry, UpdateStats


class LinearOracle:
    """Independent adjacency/postorder oracle; no CanopyBridge index is used.

    The experiment inputs have integral masses and lengths. Computing the
    common-denominator numerator with integers avoids one rational reduction per
    edge without changing the exact answer. Every edge is still scanned.
    """

    def __init__(self, parent: Sequence[int], edge_length: Sequence[int]) -> None:
        self.parent = tuple(parent)
        self.edge_length = tuple(edge_length)
        self.n = len(parent)
        self.root = self.parent.index(-1)
        children: list[list[int]] = [[] for _ in parent]
        for vertex, p in enumerate(parent):
            if p != -1:
                children[p].append(vertex)
        order: list[int] = []
        pending = [self.root]
        while pending:
            vertex = pending.pop()
            order.append(vertex)
            pending.extend(children[vertex])
        if len(order) != self.n:
            raise ValueError("invalid experimental tree")
        self.children = children
        self.postorder = tuple(reversed(order))

    def subtree_vertices(self, vertex: int) -> list[int]:
        result: list[int] = []
        pending = [vertex]
        while pending:
            item = pending.pop()
            result.append(item)
            pending.extend(self.children[item])
        return result

    def masses(self, weights: Sequence[int]) -> list[int]:
        values = list(weights)
        for vertex in self.postorder:
            p = self.parent[vertex]
            if p != -1:
                values[p] += values[vertex]
        return values

    def compare(self, left: Sequence[int], right: Sequence[int]) -> dict[str, Any]:
        a, b = sum(left), sum(right)
        if a <= 0 or b <= 0:
            raise ValueError("these normalized experiments require positive masses")
        lm, rm = self.masses(left), self.masses(right)
        numerator = sum(
            self.edge_length[v] * abs(b * lm[v] - a * rm[v])
            for v in range(self.n)
            if v != self.root
        )
        return {
            "distance": Fraction(numerator, a * b),
            "total_left": a,
            "total_right": b,
            "raw_local_changed": sum(x != y for x, y in zip(left, right)),
            "normalized_local_changed": sum(b * x != a * y for x, y in zip(left, right)),
            "dense_scan_edges": self.n - 1,
            "dense_scan_vertices": self.n,
        }


def tree_parent(shape: str, n: int) -> list[int]:
    if shape == "balanced":
        return [-1] + [(v - 1) // 2 for v in range(1, n)]
    if shape == "path":
        return [-1] + [v - 1 for v in range(1, n)]
    if shape == "star":
        return [-1] + [0] * (n - 1)
    if shape == "comb":
        if n % 2 != 1:
            raise ValueError("the comb workload uses an odd vertex count")
        spine_edges = (n - 1) // 2
        # Spine 0..spine_edges; one tooth at every nonterminal spine vertex.
        return [-1] + [v - 1 for v in range(1, spine_edges + 1)] + list(range(spine_edges))
    raise ValueError(f"unknown shape: {shape}")


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(output: Path, quick: bool) -> list[dict[str, Any]]:
    balanced_sizes = [255, 1023] if quick else [255, 1023, 4095, 16383, 65535]
    shape_sizes = [1023] if quick else [1023, 4095, 16383]
    branch_n = 1023 if quick else 16383
    branch_ks = [1, 4, 16] if quick else [1, 4, 16, 64, 256]
    seed = 20261203
    rows: list[dict[str, Any]] = []
    details: dict[str, Any] = {}

    def record(
        case_id: str,
        family: str,
        shape: str,
        bridge: CanopyBridge,
        oracle: LinearOracle,
        left: Distribution,
        right: Distribution,
        left_weights: Sequence[int],
        right_weights: Sequence[int],
        updates: UpdateStats,
        *,
        k_total: int,
        edits_left: int,
        edits_right: int,
        parameters: dict[str, Any],
    ) -> None:
        query = QueryStats()
        result = bridge.distance(left, right, stats=query)
        expected = oracle.compare(left_weights, right_weights)
        if result != expected["distance"]:
            raise AssertionError(f"{case_id}: structure {result}, oracle {expected['distance']}")
        # Check totals separately so a shared mistake in normalization cannot
        # hide a persistent update error.
        if left.total != expected["total_left"] or right.total != expected["total_right"]:
            raise AssertionError(f"{case_id}: local-weight totals disagree with the oracle")
        row = {
            "case_id": case_id,
            "family": family,
            "shape": shape,
            "n": oracle.n,
            "k_total": k_total,
            "edits_left": edits_left,
            "edits_right": edits_right,
            "total_left": str(expected["total_left"]),
            "total_right": str(expected["total_right"]),
            "raw_local_changed": expected["raw_local_changed"],
            "normalized_local_changed": expected["normalized_local_changed"],
            "primary_core_allocations": updates.core_allocations,
            "raw_core_allocations": updates.raw_allocations,
            "total_core_allocations": updates.total_core_allocations,
            "primitive_intervals": updates.primitive_intervals,
            "range_add_calls": updates.range_add_calls,
            "range_scale_calls": updates.range_scale_calls,
            "global_scales": updates.global_scales,
            "primary_update_visits": updates.primary_update_visits,
            "raw_update_visits": updates.raw_update_visits,
            "query_pair_visits": query.visits,
            "query_crossing_visits": query.crossing_visits,
            "query_total_visits": query.total_visits,
            "shared_core_calls": query.shared_core_calls,
            "sign_prunes": query.sign_prunes,
            "zero_shortcuts": query.zero_shortcuts,
            "leaf_comparisons": query.leaf_comparisons,
            "dense_scan_edges": expected["dense_scan_edges"],
            "dense_scan_vertices": expected["dense_scan_vertices"],
            "distance": str(result),
            "oracle_distance": str(expected["distance"]),
            "oracle_verified": True,
        }
        rows.append(row)
        details[case_id] = {
            "parameters": parameters,
            "update_stats": asdict(updates),
            "query_stats": asdict(query),
            "oracle": "independent adjacency/postorder integer common-denominator scan",
        }
        print(
            f"{case_id}: verified; query visits={query.total_visits}, "
            f"new cores={updates.total_core_allocations}, edges={oracle.n - 1}",
            flush=True,
        )

    for n in balanced_sizes:
        parent = tree_parent("balanced", n)
        lengths = [0] + [1] * (n - 1)
        oracle = LinearOracle(parent, lengths)
        bridge = CanopyBridge(TreeGeometry(parent, lengths))
        weights = [1] * n
        base = bridge.build(weights)

        changed = weights.copy()
        scaled_vertices = oracle.subtree_vertices(1)
        for vertex in scaled_vertices:
            changed[vertex] *= 2
        update = UpdateStats()
        scaled = base.scale_subtree(1, 2, stats=update)
        record(
            f"balanced_subtree_scale_n{n}", "subtree_scale", "balanced", bridge, oracle,
            base, scaled, weights, changed, update,
            k_total=1, edits_left=0, edits_right=1,
            parameters={"scaled_vertex": 1, "factor": 2, "scaled_vertex_count": len(scaled_vertices)},
        )

        changed = weights.copy()
        changed[n - 1] = 2
        update = UpdateStats()
        edited = base.set_weight(n - 1, 2, stats=update)
        record(
            f"balanced_deep_light_edit_n{n}", "deep_light_edit", "balanced", bridge, oracle,
            base, edited, weights, changed, update,
            k_total=1, edits_left=0, edits_right=1,
            parameters={"vertex": n - 1, "old_weight": 1, "new_weight": 2},
        )

        update = UpdateStats()
        scaled = base.scale_all(7, stats=update)
        record(
            f"balanced_global_scale_n{n}", "global_scale", "balanced", bridge, oracle,
            base, scaled, weights, [7] * n, update,
            k_total=1, edits_left=0, edits_right=1,
            parameters={"factor": 7, "normalized_probability_law_unchanged": True},
        )

    # Both descendants share the same exact base. The variable k counts the
    # combined history, rather than k changes on each branch.
    n = branch_n
    parent = tree_parent("balanced", n)
    lengths = [0] + [1] * (n - 1)
    oracle = LinearOracle(parent, lengths)
    bridge = CanopyBridge(TreeGeometry(parent, lengths))
    weights = [1] * n
    base = bridge.build(weights)
    leaf_order = list(range(n // 2, n))
    random.Random(seed).shuffle(leaf_order)
    for k in branch_ks:
        left, right = base, base
        lw, rw = weights.copy(), weights.copy()
        left_vertices, right_vertices = leaf_order[:k:2], leaf_order[1:k:2]
        update = UpdateStats()
        for vertex in left_vertices:
            left = left.set_weight(vertex, 2, stats=update)
            lw[vertex] = 2
        for vertex in right_vertices:
            right = right.set_weight(vertex, 3, stats=update)
            rw[vertex] = 3
        record(
            f"sibling_branches_n{n}_k{k}", "sibling_branches", "balanced", bridge, oracle,
            left, right, lw, rw, update,
            k_total=k, edits_left=len(left_vertices), edits_right=len(right_vertices),
            parameters={
                "seed": seed,
                "left_vertices": left_vertices,
                "right_vertices": right_vertices,
                "left_new_weight": 2,
                "right_new_weight": 3,
                "combined_history_length": k,
            },
        )

    for shape in ["path", "star", "comb"]:
        for n in shape_sizes:
            parent = tree_parent(shape, n)
            lengths = [0] + [1] * (n - 1)
            oracle = LinearOracle(parent, lengths)
            bridge = CanopyBridge(TreeGeometry(parent, lengths))
            weights = [1] * n
            base = bridge.build(weights)
            changed = weights.copy()
            changed[n - 1] = 2
            update = UpdateStats()
            edited = base.set_weight(n - 1, 2, stats=update)
            record(
                f"{shape}_point_edit_n{n}", "shape_point_edit", shape, bridge, oracle,
                base, edited, weights, changed, update,
                k_total=1, edits_left=0, edits_right=1,
                parameters={"vertex": n - 1, "old_weight": 1, "new_weight": 2},
            )

    environment = {
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "python_version": sys.version,
        "python_implementation": platform.python_implementation(),
        "platform": platform.platform(),
        "machine": platform.machine(),
        "byteorder": sys.byteorder,
        "numeric_type": "fractions.Fraction; integral oracle with final Fraction reduction",
        "random_generator": "random.Random, seed 20261203, deterministic shuffled leaf list",
        "source_sha256": digest(PROJECT / "src" / "canopybridge.py"),
        "experiment_script_sha256": digest(Path(__file__).resolve()),
        "quick_mode": quick,
        "timings_reported": False,
    }
    workload = {
        "schema_version": 1,
        "baseline": {
            "local_vertex_weight": 1,
            "nonroot_edge_length": 1,
            "root_edge_length": 0,
            "all_vertex_masses_present": True,
            "construction_cost_excluded_from_update_counts": True,
            "queries": "independently normalized exact tree 1-Wasserstein distance",
        },
        "tree_shapes": {
            "balanced": "root 0; parent[v]=(v-1)//2; n=2^h-1",
            "path": "root 0; parent[v]=v-1",
            "star": "root 0; parent[v]=0 for every v>0",
            "comb": "n=2s+1; spine 0..s; tooth s+1+j is attached to spine vertex j, 0<=j<s",
        },
        "sizes": {"balanced": balanced_sizes, "shape_comparison": shape_sizes, "sibling_n": branch_n},
        "families": {
            "subtree_scale": "one update scales the complete root-child-1 subtree by 2",
            "deep_light_edit": "one assignment changes the rightmost balanced-tree leaf from 1 to 2",
            "global_scale": "one global factor 7; normalized laws and exact distance are unchanged",
            "sibling_branches": (
                "k total point assignments split alternately between two descendants of one base; "
                "disjoint deterministically shuffled leaves; left assignments 2, right assignments 3; "
                "the two total masses differ and all normalized local probabilities change"
            ),
            "shape_point_edit": "one assignment changes vertex n-1 from 1 to 2 on each named tree shape",
        },
        "counter_semantics": {
            "primary_core_allocations": "fresh subtree-mass core nodes across all reported updates",
            "raw_core_allocations": "fresh local-weight core nodes across all reported updates",
            "query_pair_visits": "calls in paired-tree structural comparison",
            "query_crossing_visits": "calls in same-core one-chain affine absolute-value integration",
            "query_total_visits": "query_pair_visits + query_crossing_visits",
            "dense_scan_edges": "n-1 edge terms in the independent standard linear tree-cut oracle",
            "primitive_intervals": "primary heavy-chain additions plus primary subtree range scalings",
            "global_scales": "whole-root scalings, which do not allocate core nodes or add boundary intervals",
        },
        "limitations": [
            "Counters do not establish wall-clock speedups or CPU instruction ratios.",
            "Exact-rational bit complexity and garbage-collection costs are not included in arithmetic-operation bounds.",
            "The linear oracle is an unindexed comparison baseline, not a lower bound on every other possible index.",
            "These are constructed workloads demonstrating structural behavior, not a representative application trace.",
        ],
        "cases": details,
    }
    output.mkdir(parents=True, exist_ok=True)
    with (output / "scaling.csv").open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    (output / "scaling.json").write_text(
        json.dumps({"schema_version": 1, "environment": environment, "rows": rows}, indent=2) + "\n",
        encoding="utf-8",
    )
    (output / "workload_details.json").write_text(json.dumps(workload, indent=2) + "\n", encoding="utf-8")
    (output / "environment.json").write_text(json.dumps(environment, indent=2) + "\n", encoding="utf-8")
    print(f"Verified {len(rows)} cases; wrote {output}", flush=True)
    return rows


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=PROJECT / "results")
    parser.add_argument("--quick", action="store_true", help="run a smaller smoke reproduction")
    args = parser.parse_args()
    run(args.output.resolve(), args.quick)


if __name__ == "__main__":
    main()
