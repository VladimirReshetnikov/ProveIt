"""Independent full-path checks and operation-count probes.

Run from the project root:
    python3 tests/test_monoid_oracle.py

The run also writes results/monoid_oracle_results.json. No dependencies
outside Python's standard library are required.
"""

from __future__ import annotations

import json
from pathlib import Path
import random
import sys
import unittest

PROJECT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT / "src"))
from monoid_oracle import DirectedMonoidPathOracle  # noqa: E402

MODULUS = 101
IDENTITY = (1, 0, 0, 1)
RESULTS: dict[str, object] = {
    "method": "centroid decomposition; directed 2x2 matrix monoid modulo 101",
    "seed": 20261203,
    "cases": [],
}


def multiply(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    """Matrix multiplication, without instrumentation or oracle access."""
    a00, a01, a10, a11 = a
    b00, b01, b10, b11 = b
    return (
        (a00 * b00 + a01 * b10) % MODULUS,
        (a00 * b01 + a01 * b11) % MODULUS,
        (a10 * b00 + a11 * b10) % MODULUS,
        (a10 * b01 + a11 * b11) % MODULUS,
    )


class CountedMultiply:
    def __init__(self) -> None:
        self.calls = 0

    def __call__(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        self.calls += 1
        return multiply(a, b)


def direct_path(
    n: int,
    edges: list[tuple[int, int, tuple[int, ...], tuple[int, ...]]],
    start: int,
    target: int,
) -> tuple[int, ...]:
    """Full graph traversal, deliberately independent of centroid tables."""
    adj: list[list[tuple[int, tuple[int, ...]]]] = [[] for _ in range(n)]
    for u, v, uv, vu in edges:
        adj[u].append((v, uv))
        adj[v].append((u, vu))
    stack = [(start, -1, IDENTITY)]
    while stack:
        vertex, parent, product = stack.pop()
        if vertex == target:
            return product
        for neighbor, label in adj[vertex]:
            if neighbor != parent:
                stack.append((neighbor, vertex, multiply(product, label)))
    raise AssertionError("independent test graph is disconnected")


def labeled_edges(
    pairs: list[tuple[int, int]], rng: random.Random
) -> list[tuple[int, int, tuple[int, ...], tuple[int, ...]]]:
    # Arbitrary matrices can be singular; directions are drawn independently.
    return [
        (
            u,
            v,
            tuple(rng.randrange(MODULUS) for _ in range(4)),
            tuple(rng.randrange(MODULUS) for _ in range(4)),
        )
        for u, v in pairs
    ]


class MonoidOracleTests(unittest.TestCase):
    def check_case(
        self,
        name: str,
        n: int,
        edges: list[tuple[int, int, tuple[int, ...], tuple[int, ...]]],
        queries: list[tuple[int, int]],
    ) -> DirectedMonoidPathOracle[tuple[int, ...]]:
        counter = CountedMultiply()
        oracle = DirectedMonoidPathOracle(n, edges, counter, IDENTITY)
        initial = oracle.statistics()
        self.assertEqual(counter.calls, initial["construction_combine_calls"])
        self.assertEqual(
            initial["construction_combine_calls"],
            2 * (initial["component_sizes_total"] - n),
        )
        self.assertEqual(initial["product_cells"], 2 * initial["component_sizes_total"])
        floor_log_n = n.bit_length() - 1
        self.assertLessEqual(initial["max_centroid_depth"], floor_log_n)
        self.assertLessEqual(initial["component_sizes_total"], n * (floor_log_n + 1))
        self.assertLessEqual(initial["construction_combine_calls"], 2 * n * floor_log_n)

        for u, v in queries:
            before = counter.calls
            actual = oracle.path_fold(u, v)
            self.assertEqual(actual, direct_path(n, edges, u, v), (name, u, v))
            self.assertEqual(counter.calls - before, int(u != v))
        final = oracle.statistics()
        nonempty = sum(u != v for u, v in queries)
        self.assertEqual(final["query_count"], len(queries))
        self.assertEqual(final["query_combine_calls"], nonempty)
        self.assertEqual(final["lca_query_count"], nonempty)
        self.assertEqual(final["lca_table_reads"], 2 * nonempty)
        self.assertEqual(counter.calls, initial["construction_combine_calls"] + nonempty)
        RESULTS["cases"].append({"name": name, **final})
        return oracle

    def test_empty_and_singleton(self) -> None:
        empty = DirectedMonoidPathOracle(0, [], multiply, IDENTITY)
        self.assertEqual(empty.statistics()["construction_combine_calls"], 0)
        with self.assertRaises(IndexError):
            empty.path_fold(0, 0)
        self.check_case("singleton", 1, [], [(0, 0)] * 9)

    def test_order_and_direction_are_essential(self) -> None:
        a, b = (1, 1, 0, 1), (1, 0, 1, 1)
        reverse_a, reverse_b = (0, 2, 3, 4), (5, 6, 7, 8)
        self.assertNotEqual(multiply(a, b), multiply(b, a))
        self.assertNotEqual(multiply(a, reverse_a), IDENTITY)
        edges = [(0, 1, a, reverse_a), (1, 2, b, reverse_b)]
        oracle = self.check_case("direction_and_noncommutativity", 3, edges, [(u, v) for u in range(3) for v in range(3)])
        self.assertEqual(oracle.path_fold(0, 2), multiply(a, b))
        self.assertEqual(oracle.path_fold(2, 0), multiply(reverse_b, reverse_a))

    def test_chain(self) -> None:
        rng = random.Random(20261203)
        n = 127
        edges = labeled_edges([(v - 1, v) for v in range(1, n)], rng)
        self.check_case("chain_127_all_pairs", n, edges, [(u, v) for u in range(n) for v in range(n)])

    def test_star(self) -> None:
        rng = random.Random(20261204)
        n = 91
        edges = labeled_edges([(0, v) for v in range(1, n)], rng)
        self.check_case("star_91_all_pairs", n, edges, [(u, v) for u in range(n) for v in range(n)])

    def test_random_trees(self) -> None:
        rng = random.Random(20261205)
        for case in range(24):
            n = rng.randrange(2, 71)
            pairs = [(rng.randrange(v), v) for v in range(1, n)]
            edges = labeled_edges(pairs, rng)
            rng.shuffle(edges)
            queries = [(u, v) for u in range(n) for v in range(n)]
            self.check_case(f"random_{case:02d}_n{n}", n, edges, queries)

    def test_long_chain_avoids_recursion(self) -> None:
        rng = random.Random(20261206)
        n = 6000
        edges = labeled_edges([(v - 1, v) for v in range(1, n)], rng)
        queries = [(0, n - 1), (n - 1, 0), (n // 3, 2 * n // 3), (n - 1, n - 1)]
        self.check_case("long_chain_6000", n, edges, queries)

    def test_counter_reset(self) -> None:
        edges = [(0, 1, (1, 2, 3, 4), (4, 3, 2, 1))]
        oracle = self.check_case("counter_reset", 2, edges, [(0, 1), (1, 0)])
        original_build_count = oracle.statistics()["construction_combine_calls"]
        oracle.reset_query_counters()
        stats = oracle.statistics()
        self.assertEqual(stats["query_count"], 0)
        self.assertEqual(stats["query_combine_calls"], 0)
        self.assertEqual(stats["construction_combine_calls"], original_build_count)

    def test_invalid_graphs_and_vertices(self) -> None:
        one = IDENTITY
        invalid = [
            (-1, []),
            (True, []),
            (0, [(0, 0, one, one)]),
            (2, []),
            (2, [(0, 0, one, one)]),
            (2, [(0, 2, one, one)]),
            (3, [(0, 1, one, one), (0, 1, one, one)]),
            (4, [(0, 1, one, one), (1, 2, one, one), (2, 0, one, one)]),
        ]
        for n, edges in invalid:
            with self.assertRaises(ValueError):
                DirectedMonoidPathOracle(n, edges, multiply, one)
        oracle = DirectedMonoidPathOracle(1, [], multiply, one)
        for u, v in [(-1, 0), (0, 1), (True, 0), (0, 0.0)]:
            with self.assertRaises(IndexError):
                oracle.path_fold(u, v)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(MonoidOracleTests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    cases = RESULTS["cases"]
    RESULTS.update(
        {
            "status": "passed" if result.wasSuccessful() else "failed",
            "unit_tests_run": result.testsRun,
            "failures": len(result.failures),
            "errors": len(result.errors),
            "checked_tree_instances": len(cases),
            "checked_path_queries": sum(case["query_count"] for case in cases),
            "nonempty_queries": sum(case["query_combine_calls"] for case in cases),
            "maximum_query_monoid_multiplications": 1,
            "construction_count_identity_checked": "2 * (sum_of_centroid_component_sizes - n)",
            "construction_count_upper_bound_checked": "2 * n * floor(log2(n)) for n >= 1",
            "long_chain_vertices": 6000,
        }
    )
    destination = PROJECT / "results" / "monoid_oracle_results.json"
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(json.dumps(RESULTS, indent=2) + "\n", encoding="utf-8")
    print(f"Results: {destination}")
    raise SystemExit(0 if result.wasSuccessful() else 1)

