"""Run with python test_blocks.py, using only Python's standard library."""
from itertools import combinations, product
from random import Random
import unittest

from block_backend import BlockStats, contract


def direct(unaries, edges):
    q = len(unaries[0]) if unaries else 1
    total = 0
    for assignment in product(range(q), repeat=len(unaries)):
        weight = 1
        for u, table in enumerate(unaries):
            weight *= table[assignment[u]]
        for a, b, table in edges:
            weight *= table[assignment[a]][assignment[b]]
        total += weight
    return total


class BlockChecks(unittest.TestCase):
    def test_generated(self):
        rng = Random(132721)
        for trial in range(210):
            q = 2 if trial % 3 else 3
            n = rng.randrange(0, 8 if q == 2 else 6)

            def pair():
                return tuple(tuple(rng.randrange(4) for _ in range(q)) for _ in range(q))

            unary = [tuple(rng.randrange(4) for _ in range(q)) for _ in range(n)]
            edges = [(rng.randrange(n), rng.randrange(n), pair())
                     for _ in range(rng.randrange(n * 2 + 1))]
            exact = direct(unary, edges)
            with self.subTest(trial=trial):
                self.assertEqual(contract(unary, edges), exact)
                for p in (2, 6, 97):
                    self.assertEqual(contract(unary, edges, modulus=p), exact % p)
                for cap in (1, 2, 11):
                    self.assertEqual(contract(unary, edges, cap=cap), min(cap, exact))

    def test_k4_chain(self):
        # Two K4 blocks meet at vertex 3. Add a tail, an independent variable,
        # a self-pair and two separately oriented endpoint factors.
        rng = Random(157)
        n, q = 9, 3

        def matrix():
            return tuple(tuple(rng.randrange(-2, 4) for _ in range(q)) for _ in range(q))

        unary = [tuple(rng.randrange(-2, 4) for _ in range(q)) for _ in range(n)]
        edges = [(u, v, matrix()) for group in (range(4), range(3, 7))
                 for u, v in combinations(group, 2)]
        edges += [(6, 7, matrix()), (4, 4, matrix()), (3, 0, matrix())]
        stats = BlockStats()
        self.assertEqual(contract(unary, edges, modulus=1009, stats=stats),
                         direct(unary, edges) % 1009)
        self.assertEqual(stats.max_block_rank, 3)
        self.assertEqual(stats.max_core_vertices, 4)
        self.assertEqual(stats.enumerated_assignments, 2 * q ** 4)

    def test_cactus(self):
        # A long chain of triangles detects recursive graph traversals and
        # distinguishes the largest biconnected rank from total cycle rank.
        cycles = 4000
        n = 2 * cycles + 1
        table = ((1, 1), (1, 1))
        edges = [(u, v, table) for i in range(cycles)
                 for u, v in ((2*i, 2*i+1), (2*i+1, 2*i+2), (2*i+2, 2*i))]
        stats = BlockStats()
        actual = contract([(1, 1)] * n, edges, modulus=101, stats=stats)
        self.assertEqual(actual, pow(2, n, 101))
        self.assertEqual(stats.max_block_rank, 1)
        self.assertEqual(stats.cyclic_blocks, cycles)
        self.assertEqual(stats.max_core_vertices, 1)

    def test_treewidth_two_block(self):
        # Consecutive triangles share an edge. The entire graph is a single
        # biconnected block of growing rank, yet suppression removes its core.
        n = 1000
        unlike = ((0, 1, 1), (1, 0, 1), (1, 1, 0))
        edges = [(i, i + step, unlike) for step in (1, 2) for i in range(n - step)]
        stats = BlockStats()
        # A proper three-coloring is fixed by the ordered first two colors.
        actual = contract([(1, 1, 1)] * n, edges, modulus=101, stats=stats)
        self.assertEqual(actual, 6)
        self.assertEqual(stats.cyclic_blocks, 1)
        self.assertEqual(stats.max_block_rank, n - 2)
        self.assertEqual(stats.max_core_vertices, 1)

    def test_boolean_matrix_orientation(self):
        # Three-state example with exactly one satisfying assignment.
        unaries = [(1, 0, 0), (1, 1, 1), (1, 1, 1)]
        successor = ((0, 1, 0), (0, 0, 1), (1, 0, 0))
        cycle = [(0, 1, successor), (2, 0, successor), (1, 2, successor)]
        self.assertEqual(contract(unaries, cycle, cap=2), 1)
        self.assertEqual(contract(unaries, cycle + [(0, 0, successor)], cap=2), 0)

    def test_boundary_and_validation(self):
        self.assertEqual(contract([], []), 1)
        self.assertEqual(contract([(2, 3), (1, 2)], []), 15)
        with self.assertRaises(ValueError):
            contract([(-1, 1)], [], cap=2)
        with self.assertRaises(ValueError):
            contract([(1, 1)], [], modulus=2, cap=2)
        with self.assertRaises(ValueError):
            contract([(1, 1)], [(0, 0, ((1,),))])


if __name__ == '__main__':
    unittest.main(verbosity=2)
