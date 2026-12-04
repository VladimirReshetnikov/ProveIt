#!/usr/bin/env python3
"""Reproducible structural complexity probes for GaugeChain.

Run from any directory:
    python3 /path/to/GaugeChain/scripts/probe_complexity.py

Default outputs are artifacts/complexity.csv and artifacts/complexity_summary.json.
No elapsed-time measurement or wall-clock speedup claim is made.  Counter
assertions are regression guards; the paper's algebra and AVL argument supply
the asymptotic proof.

The eager comparator applies H(i)^(-1) A_i H(i+1) separately to every targeted
factor.  It is actually executed through --eager-limit (default 8192), and its
counts at larger sizes are labeled analytic.  The eager comparator for the
100-sibling workload is always analytic; those eager siblings are not executed.

leaf_factor_updates counts calls which create an acted leaf node.  An isolated,
transparent wrapper around the module's _apply helper collects this count and
is restored immediately after each measurement.  Queries may evaluate a leaf
factor without creating an acted leaf node; those are not leaf *updates*.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import sys
from pathlib import Path
from typing import Any, Callable, Sequence

PROJECT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT / "src"))
import gauge_chain as gc
from gauge_chain import Context, Gauge, GaugeChain, Matrix


DEFAULT_SIZES = (32, 128, 512, 2048, 8192, 32768)
MODULUS = 1_000_003
FRAME_H = {(0, 1): (3, 5), (1, 2): (7, 11), (0, 2): (13, 17, 19)}
FRAME_K = {(0, 1): (23, 29), (1, 2): (31, 37), (0, 2): (41, 43, 47)}
COUNTERS = tuple(gc.Stats.__dataclass_fields__)


def mix64(value: int) -> int:
    """Fixed SplitMix-style integer mixer; no platform-dependent RNG state."""
    mask = (1 << 64) - 1
    value = (value + 0x9E3779B97F4A7C15) & mask
    value = ((value ^ (value >> 30)) * 0xBF58476D1CE4E5B9) & mask
    value = ((value ^ (value >> 27)) * 0x94D049BB133111EB) & mask
    return value ^ (value >> 31)


def factors(n: int) -> list[Matrix]:
    """Varied dense 3x3 factors, with an explicitly singular factor every 11 places."""
    values = []
    for index in range(n):
        rows = [tuple(mix64(9 * index + 3 * i + j + 271828) % MODULUS
                      for j in range(3)) for i in range(3)]
        if index % 11 == 0:
            rows[2] = rows[0]
        values.append(tuple(rows))
    return values


def sibling_frame(ctx: Context, index: int) -> Gauge:
    s = index + 1
    return ctx.gauge({(0, 1): (3 + 2*s, 5 + 3*s),
                      (1, 2): (7 + 5*s, 11 + 7*s),
                      (0, 2): (13 + 11*s, 17 + 13*s, 19 + 17*s)})


def measure(ctx: Context, action: Callable[[], Any]) -> tuple[Any, dict[str, int]]:
    """Measure precisely the action, excluding input construction and verification."""
    leaf_updates = 0
    original_apply = gc._apply

    def counted_apply(context: Context, node: Any, tag: Any) -> Any:
        nonlocal leaf_updates
        result = original_apply(context, node, tag)
        if (context is ctx and node is not None and node.length == 1
                and result is not node):
            leaf_updates += 1
        return result

    ctx.reset_stats()
    gc._apply = counted_apply
    try:
        result = action()
        counts = ctx.stats.snapshot()
    finally:
        gc._apply = original_apply
    counts["leaf_factor_updates"] = leaf_updates
    return result, counts


def eager_gauge(values: Sequence[Matrix], frame: Gauge, start: int = 0,
                end: int | None = None) -> tuple[list[Matrix], dict[str, int | str]]:
    """Explicit persistent eager baseline with local coordinates on [start,end)."""
    ctx = frame.context
    if end is None:
        end = len(values)
    out = list(values)
    transformed = 0
    ctx.reset_stats()
    for i in range(start, end):
        local = i - start
        left = ctx.inverse_unitriangular(frame.evaluate(local))
        out[i] = ctx.multiply(ctx.multiply(left, values[i]), frame.evaluate(local + 1))
        transformed += 1
    counts = ctx.stats.snapshot()
    assert counts["matrix_multiplications"] == 2 * transformed
    assert counts["matrix_inversions"] == transformed
    assert counts["tag_evaluations"] == 2 * transformed
    return out, {"eager_execution": "measured",
                 "eager_factor_transformations": transformed,
                 "eager_matrix_multiplications": counts["matrix_multiplications"],
                 "eager_matrix_inversions": counts["matrix_inversions"],
                 "eager_tag_evaluations": counts["tag_evaluations"],
                 "eager_materialized_result_factors": len(values)}


def analytic_eager(targeted: int, result_length: int) -> dict[str, int | str]:
    return {"eager_execution": "analytic",
            "eager_factor_transformations": targeted,
            "eager_matrix_multiplications": 2 * targeted,
            "eager_matrix_inversions": targeted,
            "eager_tag_evaluations": 2 * targeted,
            "eager_materialized_result_factors": result_length}


def no_eager_comparator() -> dict[str, Any]:
    return {"eager_execution": "not_applicable",
            "eager_factor_transformations": None,
            "eager_matrix_multiplications": None,
            "eager_matrix_inversions": None,
            "eager_tag_evaluations": None,
            "eager_materialized_result_factors": None}


def endpoint_action(ctx: Context, frame: Gauge, product: Matrix,
                    start: int, end: int) -> Matrix:
    return ctx.multiply(ctx.multiply(ctx.inverse_unitriangular(frame.evaluate(start)), product),
                        frame.evaluate(end))


def run_size(n: int, eager_limit: int, sibling_count: int) -> list[dict[str, Any]]:
    values = factors(n)
    ctx = Context(m=3, r=1, modulus=MODULUS)
    source = GaugeChain.from_matrices(ctx, values)
    h, k = ctx.gauge(FRAME_H), ctx.gauge(FRAME_K)
    source_product = source.product
    source_root = source._root
    source_height = source.height
    logarithm = math.ceil(math.log2(n + 2))
    start, end = n // 3, 2*n // 3 + 1
    rows: list[dict[str, Any]] = []

    def record(operation: str, counts: dict[str, int], result_height: int | None,
               eager: dict[str, Any], targeted: int = 0, repetitions: int = 1,
               bounds: tuple[int, int] | None = None,
               visit_limit: int | None = None,
               allocation_limit: int | None = None) -> None:
        if visit_limit is not None:
            assert counts["node_visits"] <= visit_limit, (n, operation, counts)
        if allocation_limit is not None:
            assert counts["allocations"] <= allocation_limit, (n, operation, counts)
        rows.append({"n": n, "operation": operation, "repetitions": repetitions,
                     "range_start": None if bounds is None else bounds[0],
                     "range_end": None if bounds is None else bounds[1],
                     "targeted_factor_positions": targeted,
                     "ceil_log2_n_plus_2": logarithm,
                     "source_height": source_height, "result_height": result_height,
                     "node_visit_guard": visit_limit,
                     "node_allocation_guard": allocation_limit,
                     **counts, **eager})

    full, full_counts = measure(ctx, lambda: source.gauge(h))
    assert full_counts["allocations"] == 1
    assert full_counts["matrix_multiplications"] == 2
    assert full_counts["node_visits"] == 0
    assert full_counts["leaf_factor_updates"] == 0
    assert full.product == endpoint_action(ctx, h, source_product, 0, n)
    eager_full: list[Matrix] | None = None
    eager_ctx = Context(m=3, r=1, modulus=MODULUS)
    eh, ek = eager_ctx.gauge(FRAME_H), eager_ctx.gauge(FRAME_K)
    if n <= eager_limit:
        eager_full, full_baseline = eager_gauge(values, eh)
        assert full.to_list() == eager_full
    else:
        full_baseline = analytic_eager(n, n)
    record("whole_gauge", full_counts, full.height, full_baseline,
           targeted=n, bounds=(0, n), visit_limit=0, allocation_limit=1)

    twice, tagged_counts = measure(ctx, lambda: full.gauge(k))
    assert tagged_counts["allocations"] == 1
    assert tagged_counts["matrix_multiplications"] == 2
    assert tagged_counts["tag_compositions"] == 1
    assert tagged_counts["node_visits"] == 0
    assert tagged_counts["leaf_factor_updates"] == 0
    assert twice.product == endpoint_action(ctx, k, full.product, 0, n)
    assert twice.storage_stats()["max_tag_coefficients"] <= ctx.tag_capacity
    if eager_full is not None:
        eager_twice, tagged_baseline = eager_gauge(eager_full, ek)
        assert twice.to_list() == eager_twice
    else:
        tagged_baseline = analytic_eager(n, n)
    record("whole_gauge_tagged", tagged_counts, twice.height, tagged_baseline,
           targeted=n, bounds=(0, n), visit_limit=0, allocation_limit=1)

    interval, interval_counts = measure(ctx, lambda: full.range_gauge(start, end, k))
    if eager_full is not None:
        eager_interval, interval_baseline = eager_gauge(eager_full, ek, start, end)
        assert interval.to_list() == eager_interval
    else:
        interval_baseline = analytic_eager(end - start, n)
    # Exact local-range identity, independently of the whole-chain stored product.
    assert interval.range_product(start, end) == endpoint_action(
        ctx, k, full.range_product(start, end), 0, end - start)
    assert interval.range_product(0, start) == full.range_product(0, start)
    assert interval.range_product(end, n) == full.range_product(end, n)
    interval.validate()
    record("interval_gauge", interval_counts, interval.height, interval_baseline,
           targeted=end - start, bounds=(start, end),
           visit_limit=40*(logarithm + 1), allocation_limit=80*(logarithm + 1))

    point, point_counts = measure(ctx, lambda: full.get(n // 2))
    assert point_counts["allocations"] == 0
    assert point_counts["leaf_factor_updates"] == 0
    assert point == endpoint_action(ctx, h, values[n // 2], n // 2, n // 2 + 1)
    record("point_query_after_gauge", point_counts, None, no_eager_comparator(),
           bounds=(n // 2, n // 2 + 1),
           visit_limit=2*logarithm + 4, allocation_limit=0)

    block_product, query_counts = measure(ctx, lambda: full.range_product(start, end))
    assert query_counts["allocations"] == 0
    assert query_counts["leaf_factor_updates"] == 0
    assert block_product == endpoint_action(ctx, h, source.range_product(start, end), start, end)
    record("range_query_after_gauge", query_counts, None, no_eager_comparator(),
           bounds=(start, end), visit_limit=8*(logarithm + 1), allocation_limit=0)

    split_parts: list[GaugeChain] = []

    def split_reconcat() -> GaugeChain:
        left, right = full.split(start)
        split_parts.extend((left, right))
        return left.concat(right)

    rejoined, split_counts = measure(ctx, split_reconcat)
    assert rejoined.product == full.product
    assert split_parts[0].product == full.range_product(0, start)
    assert split_parts[1].product == full.range_product(start, n)
    rejoined.validate()
    record("split_reconcat", split_counts, rejoined.height, no_eager_comparator(),
           bounds=(start, start),
           visit_limit=32*(logarithm + 1), allocation_limit=64*(logarithm + 1))

    sibling_tags = [sibling_frame(ctx, index) for index in range(sibling_count)]
    siblings, sibling_counts = measure(ctx, lambda: [full.gauge(tag) for tag in sibling_tags])
    assert sibling_counts["allocations"] == sibling_count
    assert sibling_counts["matrix_multiplications"] == 2*sibling_count
    assert sibling_counts["node_visits"] == 0
    assert sibling_counts["leaf_factor_updates"] == 0
    assert sibling_counts["tag_compositions"] == sibling_count
    # Every sibling is checked; no operation is derived from the previous sibling.
    for tag, child in zip(sibling_tags, siblings):
        assert child.product == endpoint_action(ctx, tag, full.product, 0, n)
        assert child._root is not full._root
        assert child._root.left is full._root.left
        assert child._root.right is full._root.right
    record("sibling_gauges", sibling_counts, full.height,
           analytic_eager(sibling_count*n, sibling_count*n),
           targeted=sibling_count*n, repetitions=sibling_count, bounds=(0, n),
           visit_limit=0, allocation_limit=sibling_count)

    assert source._root is source_root and source.product == source_product
    for position in (0, n // 2, n - 1):
        assert source.get(position) == values[position]
    assert full.product == endpoint_action(ctx, h, source_product, 0, n)
    return rows


def summarize(rows: list[dict[str, Any]], sizes: Sequence[int], eager_limit: int,
              sibling_count: int) -> dict[str, Any]:
    operations = sorted({row["operation"] for row in rows})
    grouped = {}
    for name in operations:
        selected = [row for row in rows if row["operation"] == name]
        grouped[name] = {
            "node_visits": [row["node_visits"] for row in selected],
            "rope_node_allocations": [row["allocations"] for row in selected],
            "matrix_multiplications": [row["matrix_multiplications"] for row in selected],
            "leaf_factor_updates": [row["leaf_factor_updates"] for row in selected],
            "max_node_visits_per_log": round(max(
                row["node_visits"] / row["ceil_log2_n_plus_2"] for row in selected), 8),
            "max_allocations_per_log": round(max(
                row["allocations"] / row["ceil_log2_n_plus_2"] for row in selected), 8),
        }
    return {
        "schema_version": 1,
        "successful": True,
        "sizes": list(sizes),
        "m": 3, "r": 1, "modulus": MODULUS,
        "variable_frame_coefficient_capacity": 7,
        "physical_frame_coefficient_capacity_including_diagonal": 10,
        "eager_execution_limit": eager_limit,
        "siblings_per_size": sibling_count,
        "rows": len(rows),
        "methods": {
            "measurement": "Structural operation counters; no elapsed-time measurements.",
            "factors": "Deterministic mixed 64-bit integers reduced modulo 1000003; every eleventh factor has a repeated row.",
            "root_actions": "Measured once from an untagged source and once from an already tagged source.",
            "interval_action": "Acts locally on [n//3, 2*n//3+1) of the already tagged source.",
            "queries": "Point and interval queries from the already tagged source; temporary algebra objects are not rope nodes.",
            "siblings": "Every child derives directly from the same retained tagged source, with distinct frames.",
            "eager": "Explicit factor-by-factor evaluation through the stated size limit; larger sizes and all sibling eager comparators are analytic counts and are labeled in the CSV.",
            "leaf_updates": "Transparent temporary instrumentation of _apply counts newly acted leaf nodes; the wrapper is removed after every measurement.",
            "verification": "Exact endpoint identities, eager factor comparisons at executed sizes, retained-source checks, and AVL/product validation after interval updates and split/reconcat.",
            "guards": "Conservative logarithmic regression bounds derived from the implementation's path operations; finite probes do not establish an asymptotic theorem.",
        },
        "assertions": {
            "whole_action_rope_nodes": 1,
            "whole_action_dense_matrix_multiplications": 2,
            "whole_action_leaf_updates": 0,
            "query_rope_node_allocations": 0,
            "sibling_rope_nodes_per_child": 1,
            "all_logarithmic_guards_passed": True,
            "all_value_and_persistence_checks_passed": True,
        },
        "by_operation": grouped,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sizes", type=int, nargs="+", default=list(DEFAULT_SIZES))
    parser.add_argument("--eager-limit", type=int, default=8192)
    parser.add_argument("--siblings", type=int, default=100)
    parser.add_argument("--output-dir", type=Path, default=PROJECT / "artifacts")
    args = parser.parse_args()
    if any(n < 4 for n in args.sizes) or args.eager_limit < 0 or args.siblings < 1:
        parser.error("sizes must be >=4, eager limit nonnegative, and siblings positive")
    if len(set(args.sizes)) != len(args.sizes):
        parser.error("sizes must be distinct")
    sizes = sorted(args.sizes)
    rows = []
    for n in sizes:
        rows.extend(run_size(n, args.eager_limit, args.siblings))
        print(f"Verified structural probes at n={n}", flush=True)

    summary = summarize(rows, sizes, args.eager_limit, args.siblings)
    args.output_dir.mkdir(parents=True, exist_ok=True)
    csv_path = args.output_dir / "complexity.csv"
    json_path = args.output_dir / "complexity_summary.json"
    with csv_path.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    json_path.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Wrote {len(rows)} rows to {csv_path}")
    print(f"Summary: {json_path}")


if __name__ == "__main__":
    main()
