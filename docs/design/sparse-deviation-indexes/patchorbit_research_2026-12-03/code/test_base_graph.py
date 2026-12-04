"""Independent orbit/parent-walk tests for the static baseline index."""

from __future__ import annotations

import itertools
import json
import random
import sys
import unittest

from base_graph import BaseGraph


SUMMARY = {
    "graphs": 0,
    "jump_checks": 0,
    "ancestor_checks": 0,
    "lca_checks": 0,
    "ancestry_predicate_checks": 0,
}


def orbit(successor: tuple[int, ...], start: int) -> tuple[list[int], int]:
    """Follow raw pointers until the first repeated vertex."""
    seen = {}
    sequence = []
    v = start
    while v not in seen:
        seen[v] = len(sequence)
        sequence.append(v)
        v = successor[v]
    return sequence, seen[v]


def orbit_jump(sequence: list[int], cycle_start: int, steps: int) -> int:
    if steps < len(sequence):
        return sequence[steps]
    return sequence[
        cycle_start + (steps - cycle_start) % (len(sequence) - cycle_start)
    ]


class BaseGraphTests(unittest.TestCase):
    def check_graph(self, successor, exhaustive: bool = True) -> BaseGraph:
        successor = tuple(successor)
        base = BaseGraph(successor)
        n = len(successor)
        SUMMARY["graphs"] += 1
        self.assertLessEqual(base.ladder_cells, 2 * n)
        self.assertEqual(sorted(base.tin), list(range(n)))
        expected_roots = []
        expected_chains = []
        for v in range(n):
            sequence, cycle_start = orbit(successor, v)
            r = min(sequence[cycle_start:])
            expected_roots.append(r)
            # This independently reconstructs the selected cut-tree path.
            chain = [v]
            while chain[-1] != r:
                chain.append(successor[chain[-1]])
            expected_chains.append(chain)
            self.assertEqual(base.root[v], r)
            self.assertEqual(base.depth[v], len(chain) - 1)
            self.assertEqual(base.cycle_length[r], len(sequence) - cycle_start)
            for d, expected in enumerate(chain):
                self.assertEqual(base.tree_ancestor(v, d), expected)
                SUMMARY["ancestor_checks"] += 1
            steps = list(range(4 * n + 3)) if exhaustive else [0, 1, n, 2*n+1]
            steps += [10**80 + v, (1 << 127) + 5*v]
            for t in steps:
                self.assertEqual(base.jump(v, t), orbit_jump(sequence, cycle_start, t))
                SUMMARY["jump_checks"] += 1
        self.assertEqual(base.roots, tuple(sorted(set(expected_roots))))
        for a in range(n):
            for b in range(n):
                if exhaustive or (a * n + b) % max(1, n // 3) == 0:
                    common = set(expected_chains[b])
                    expected = next((v for v in expected_chains[a] if v in common), None)
                    self.assertEqual(base.lca(a, b), expected)
                    SUMMARY["lca_checks"] += 1
                    self.assertEqual(base.is_ancestor(a, b), a in common)
                    SUMMARY["ancestry_predicate_checks"] += 1
        return base

    def test_exhaustive_small_functions(self) -> None:
        self.check_graph(())
        for n in range(1, 6):
            for successor in itertools.product(range(n), repeat=n):
                self.check_graph(successor)

    def test_random_functions(self) -> None:
        rng = random.Random(0xBA5E0)
        for _ in range(160):
            n = rng.randrange(6, 170)
            self.check_graph([rng.randrange(n) for _ in range(n)], exhaustive=False)

    def test_ladders_on_branching_trees(self) -> None:
        # Binary tree, broom and deliberately unbalanced branching.
        self.check_graph([0] + [(i-1)//2 for i in range(1, 257)], exhaustive=False)
        self.check_graph([0] + list(range(99)) + [99] * 157, exhaustive=False)
        rng = random.Random(0x1ADD3)
        for n in [31, 63, 127, 255, 511]:
            self.check_graph([0] + [rng.randrange(i) for i in range(1, n)], exhaustive=False)

    def test_deep_chain_is_iterative(self) -> None:
        n = 20000
        base = BaseGraph([0] + list(range(n-1)))
        SUMMARY["graphs"] += 1
        self.assertEqual(base.ladder_cells, n)
        rng = random.Random(0xC4A17)
        for _ in range(2500):
            v = rng.randrange(n)
            d = rng.randrange(v+1)
            self.assertEqual(base.tree_ancestor(v, d), v-d)
            self.assertEqual(base.jump(v, d), v-d)
            self.assertEqual(base.jump(v, 10**100), 0)
            a = rng.randrange(n)
            self.assertEqual(base.lca(a, v), min(a, v))
            SUMMARY["ancestor_checks"] += 1
            SUMMARY["jump_checks"] += 2
            SUMMARY["lca_checks"] += 1

    def test_long_cycle(self) -> None:
        n = 4097
        successor = list(range(1, n)) + [0]
        base = BaseGraph(successor)
        SUMMARY["graphs"] += 1
        rng = random.Random(0xC1C1E)
        for _ in range(2500):
            v = rng.randrange(n)
            t = rng.getrandbits(200)
            self.assertEqual(base.jump(v, t), (v+t) % n)
            SUMMARY["jump_checks"] += 1

    def test_self_loops_and_disjoint_components(self) -> None:
        self.check_graph(range(20))
        self.check_graph([1, 2, 0, 3, 5, 4, 5, 6, 9, 8, 9, 10])

    def test_input_contract(self) -> None:
        for bad in [[1], [-1], [0, 2]]:
            with self.assertRaises(ValueError):
                BaseGraph(bad)
        with self.assertRaises(TypeError):
            BaseGraph([0.0])
        base = BaseGraph([0, 0, 1])
        for v in [-1, 3]:
            with self.assertRaises(IndexError):
                base.jump(v, 1)
        for d in [-1, 3]:
            with self.assertRaises(ValueError):
                base.tree_ancestor(2, d)
        with self.assertRaises(ValueError):
            base.jump(0, -1)
        with self.assertRaises(IndexError):
            BaseGraph([]).jump(0, 0)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    print("BASE_GRAPH_SUMMARY=" + json.dumps(SUMMARY, sort_keys=True))
    raise SystemExit(0 if result.wasSuccessful() else 1)
