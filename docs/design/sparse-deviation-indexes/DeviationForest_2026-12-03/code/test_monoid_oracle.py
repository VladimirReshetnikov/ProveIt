"""Independent all-pairs checks for the static centroid monoid path oracle.

Run from any directory:
    python code/test_monoid_oracle.py

The oracle is checked against breadth-first traversal of each original tree,
using an independently written 2x2 matrix multiply over F_101.  Inputs include
noncommuting matrices, zero and rank-one matrices, unrelated reverse labels,
lines, stars, binary trees, and 48 seeded random trees of 35--60 vertices.
Each answer is checked, the chosen centroid is checked against original-tree
distances, and the instrumented product routine must be called exactly once
per query.  Counts are reproducible; elapsed time is informational only.
"""

from __future__ import annotations

import argparse
from collections import Counter, deque
import json
from pathlib import Path
import random
import time

from monoid_oracle import StaticMonoidPathOracle


PRIME = 101
IDENTITY = (1, 0, 0, 1)


def multiply_reference(a, b):
    """Loop-based reference, separate from the measured unrolled operation."""
    return tuple(
        sum(a[2 * i + k] * b[2 * k + j] for k in range(2)) % PRIME
        for i in range(2)
        for j in range(2)
    )


class MeasuredMultiply:
    def __init__(self):
        self.calls = 0

    def __call__(self, a, b):
        self.calls += 1
        return (
            (a[0] * b[0] + a[1] * b[2]) % PRIME,
            (a[0] * b[1] + a[1] * b[3]) % PRIME,
            (a[2] * b[0] + a[3] * b[2]) % PRIME,
            (a[2] * b[1] + a[3] * b[3]) % PRIME,
        )


def determinant(a):
    return (a[0] * a[3] - a[1] * a[2]) % PRIME


def sample_matrix(rng, kind):
    kind %= 6
    if kind == 0:
        return (0, 0, 0, 0)
    if kind == 1:
        x, y, z, w = (rng.randrange(PRIME) for _ in range(4))
        return (x * z % PRIME, x * w % PRIME, y * z % PRIME, y * w % PRIME)
    if kind == 2:
        return (1, rng.randrange(1, PRIME), 0, 1)
    if kind == 3:
        return (1, 0, rng.randrange(1, PRIME), 1)
    if kind == 4:
        return (rng.randrange(1, PRIME), 0, 0, 0)
    return tuple(rng.randrange(PRIME) for _ in range(4))


def original_graph(n, edges):
    graph = [[] for _ in range(n)]
    for u, v, uv, vu in edges:
        graph[u].append((v, uv))
        graph[v].append((u, vu))
    return graph


def bfs_products(graph, source):
    """Independent products and unweighted distances from one original vertex."""
    products = [None] * len(graph)
    distance = [-1] * len(graph)
    products[source] = IDENTITY
    distance[source] = 0
    queue = deque([source])
    while queue:
        u = queue.popleft()
        for v, uv in graph[u]:
            if distance[v] != -1:
                continue
            products[v] = multiply_reference(products[u], uv)
            distance[v] = distance[u] + 1
            queue.append(v)
    return products, distance


def make_edges(n, shape, rng):
    edges = []
    for v in range(1, n):
        if shape == "line":
            u = v - 1
        elif shape == "star":
            u = 0
        elif shape == "binary":
            u = (v - 1) // 2
        elif shape == "random":
            u = rng.randrange(v)
        else:
            raise ValueError(shape)
        uv = sample_matrix(rng, 2 * v + rng.randrange(6))
        vu = sample_matrix(rng, 2 * v + 1 + rng.randrange(6))
        # Relabel and reorder later; original numerical IDs have no
        # relationship to the centroid decomposition or traversal direction.
        edges.append((u, v, uv, vu))
    permutation = list(range(n))
    rng.shuffle(permutation)
    edges = [(permutation[u], permutation[v], uv, vu) for u, v, uv, vu in edges]
    for i, (u, v, uv, vu) in enumerate(edges):
        if rng.randrange(2):
            edges[i] = (v, u, vu, uv)
    rng.shuffle(edges)
    return edges


def verify(random_trees=48, seed=20261203):
    started = time.perf_counter()
    assertions = Counter()

    def check(condition, category, detail=""):
        if not condition:
            raise AssertionError(f"{category}: {detail}")
        assertions[category] += 1

    def rejects(operation, exception=(ValueError, TypeError)):
        try:
            operation()
        except exception:
            assertions["invalid_input_rejections"] += 1
        else:
            raise AssertionError("invalid input was accepted")

    # A deliberate short example makes noncommutativity and orientation
    # observable even if a longer random path contains a zero matrix.
    a, b = (1, 1, 0, 1), (1, 0, 1, 1)
    reverse_a, reverse_b = (2, 0, 0, 0), (0, 3, 0, 0)
    check(multiply_reference(a, b) != multiply_reference(b, a),
          "noncommutativity_witness")
    smoke = StaticMonoidPathOracle(
        3, [(0, 1, a, reverse_a), (1, 2, b, reverse_b)],
        MeasuredMultiply(), IDENTITY)
    check(smoke.path_product(0, 2) == multiply_reference(a, b),
          "orientation_smoke_checks")
    check(smoke.path_product(2, 0) == multiply_reference(reverse_b, reverse_a),
          "orientation_smoke_checks")
    check(smoke.path_product(0, 2) != smoke.path_product(2, 0),
          "orientation_smoke_checks")
    check(smoke.path_product(1, 1) == IDENTITY, "identity_smoke_checks")

    rng = random.Random(seed)
    cases = [(shape, n) for shape in ("line", "star", "binary")
             for n in (1, 2, 7, 31, 60)]
    cases += [("random", rng.randrange(35, 61)) for _ in range(random_trees)]
    totals = Counter()
    maxima = Counter()
    shapes = Counter()
    for case_id, (shape, n) in enumerate(cases):
        edges = make_edges(n, shape, rng)
        measured = MeasuredMultiply()
        index = StaticMonoidPathOracle(n, edges, measured, IDENTITY)
        report = index.size_report()
        check(measured.calls == index.construction_operations,
              "construction_operation_checks")
        check(index.construction_operations == 2 * (report["path_table_pairs"] - n),
              "construction_operation_checks")
        check(report["path_table_pairs"] <= n * n.bit_length(),
              "global_table_bounds")
        check(report["centroid_levels"] <= n.bit_length(),
              "global_table_bounds")
        for v in range(n):
            depth = index.centroid_depth[v]
            check(len(index.to_centroid[v]) == depth + 1,
                  "table_depth_checks")
            check(len(index.from_centroid[v]) == depth + 1,
                  "table_depth_checks")
            check(index.to_centroid[v][depth] == IDENTITY,
                  "centroid_identity_checks")
            check(index.from_centroid[v][depth] == IDENTITY,
                  "centroid_identity_checks")
            if v != index.centroid_root:
                parent = index.centroid_parent[v]
                check(index.centroid_depth[parent] + 1 == depth,
                      "centroid_parent_depth_checks")
                check(2 * index.component_size[v] <= index.component_size[parent],
                      "centroid_balance_checks")

        graph = original_graph(n, edges)
        baseline = [bfs_products(graph, u) for u in range(n)]
        for u in range(n):
            products, distance = baseline[u]
            for v in range(n):
                calls_before = measured.calls
                answer = index.path_product(u, v)
                check(answer == products[v], "all_pairs_matrix_equalities",
                      f"case={case_id}, shape={shape}, n={n}, u={u}, v={v}")
                check(measured.calls == calls_before + 1,
                      "one_monoid_operation_per_query")
                c = index.separator(u, v)
                check(distance[c] + baseline[c][1][v] == distance[v],
                      "centroid_on_original_path")
        check(measured.calls - index.construction_operations == n * n,
              "aggregate_query_operation_checks")
        totals["vertices"] += n
        totals["oriented_edge_labels"] += 2 * len(edges)
        totals["singular_oriented_edge_labels"] += sum(
            determinant(label) == 0 for e in edges for label in e[2:])
        totals["asymmetric_edges"] += sum(uv != vu for _, _, uv, vu in edges)
        totals["all_pairs_queries"] += n * n
        totals["path_table_pairs"] += report["path_table_pairs"]
        totals["construction_monoid_operations"] += index.construction_operations
        maxima["vertices"] = max(maxima["vertices"], n)
        maxima["centroid_levels"] = max(maxima["centroid_levels"], report["centroid_levels"])
        shapes[shape] += 1

    rejects(lambda: StaticMonoidPathOracle(0, [], multiply_reference, IDENTITY))
    rejects(lambda: StaticMonoidPathOracle(2, [(0, 0, a, b)], multiply_reference, IDENTITY))
    rejects(lambda: StaticMonoidPathOracle(2, [(0, 2, a, b)], multiply_reference, IDENTITY))
    rejects(lambda: StaticMonoidPathOracle(3, [(0, 1, a, b)], multiply_reference, IDENTITY))
    rejects(lambda: StaticMonoidPathOracle(
        3, [(0, 1, a, b), (0, 1, b, a)], multiply_reference, IDENTITY))
    rejects(lambda: StaticMonoidPathOracle(
        4, [(0, 1, a, b), (1, 2, b, a), (2, 0, a, b)],
        multiply_reference, IDENTITY))
    rejects(lambda: StaticMonoidPathOracle(1, [], None, IDENTITY))
    rejects(lambda: smoke.path_product(-1, 0))
    rejects(lambda: smoke.path_product(0, 3))
    rejects(lambda: smoke.path_product(0.5, 1))

    return {
        "status": "passed",
        "artifact": "StaticMonoidPathOracle",
        "seed": seed,
        "field_modulus": PRIME,
        "matrix_order": 2,
        "tested_trees": len(cases),
        "tree_shapes": dict(shapes),
        "totals": dict(totals),
        "maxima": dict(maxima),
        "assertions_by_category": dict(assertions),
        "total_assertions": sum(assertions.values()),
        "reference": "Independent BFS on each original tree; loop-based matrix multiplication",
        "query_cost_evidence": "Exactly one instrumented monoid operation for every all-pairs query",
        "scope": "Static baseline monoid oracle; does not implement a dynamic monoid forest backend",
        "elapsed_seconds": round(time.perf_counter() - started, 6),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--random-trees", type=int, default=48)
    parser.add_argument("--seed", type=int, default=20261203)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parents[1] / "monoid_validation.json")
    args = parser.parse_args()
    if args.random_trees < 0:
        parser.error("--random-trees must be nonnegative")
    result = verify(args.random_trees, args.seed)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
