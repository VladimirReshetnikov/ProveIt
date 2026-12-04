"""Behavioral tests against dense arrays and an independent transport optimizer."""
import random
import unittest
from dataclasses import FrozenInstanceError
from fractions import Fraction as F

from canopybridge import CanopyBridge, QueryStats, TreeGeometry, UpdateStats
from oracle import (dense_distance, descendants, dual_certificate,
                    matching_distance, subtree_masses)

METRICS = {}


class CanopyBridgeTests(unittest.TestCase):
    def test_worked_example(self):
        p = [-1, 0, 0, 1, 1, 2, 2]
        ell = [0, 2, 3, 1, 1, 1, 1]
        bridge = CanopyBridge(TreeGeometry(p, ell))
        a = bridge.build([0, 0, 0, 1, 1, 1, 1])
        b = a.scale_subtree(1, 2)
        self.assertEqual(bridge.distance(a, b), F(7, 6))
        self.assertEqual(a.weights(), (0, 0, 0, 1, 1, 1, 1))
        self.assertEqual(b.weights(), (0, 0, 0, 2, 2, 1, 1))
        self.assertEqual(b.total, 6)
        self.assertEqual(bridge.edge_flow(a, b, 1), F(-1, 6))
        self.assertEqual(bridge.edge_flow(a, b, 2), F(1, 6))

    def test_branching_against_dense_oracle(self):
        rng = random.Random(20261203)
        comparisons = 0
        for trial in range(24):
            n = rng.choice([1, 2, 3, 7, 15, 31, 64, 97])
            shape = trial % 4
            if shape == 0:
                p = [-1] + [v - 1 for v in range(1, n)]
            elif shape == 1:
                p = [-1] + [0] * (n - 1)
            elif shape == 2:
                p = [-1] + [(v - 1) // 2 for v in range(1, n)]
            else:
                p = [-1] + [rng.randrange(v) for v in range(1, n)]
            ell = [F(0)] + [F(rng.randrange(0, 9), rng.randrange(1, 5))
                            for _ in range(n - 1)]
            bridge = CanopyBridge(TreeGeometry(p, ell))
            initial = tuple(F(rng.randrange(6)) for _ in range(n))
            versions = [(bridge.build(initial), initial)]
            for step in range(100):
                old, dense = rng.choice(versions)
                expected = list(dense)
                vertex = rng.randrange(n)
                operation = rng.randrange(3)
                if operation == 0:
                    value = F(rng.randrange(12), rng.randrange(1, 5))
                    new = old.set_weight(vertex, value)
                    expected[vertex] = value
                else:
                    factor = rng.choice([F(0), F(1, 3), F(1, 2), F(1), F(2), F(3)])
                    if operation == 1:
                        new = old.scale_subtree(vertex, factor)
                        chosen = descendants(p, vertex)
                    else:
                        new = old.scale_all(factor)
                        chosen = range(n)
                    for v in chosen:
                        expected[v] *= factor
                expected = tuple(expected)
                versions.append((new, expected))
                self.assertEqual(new.weights(), expected)
                self.assertEqual(old.weights(), dense)
                self.assertEqual(new.total, sum(expected))
                masses = subtree_masses(p, expected)
                for v in {0, vertex, rng.randrange(n)}:
                    self.assertEqual(new.weight(v), expected[v])
                    self.assertEqual(new.subtree_mass(v), masses[v])
                for other, other_dense in rng.sample(versions, min(3, len(versions))):
                    if sum(expected) and sum(other_dense):
                        want = dense_distance(p, ell, expected, other_dense)
                        got = bridge.distance(new, other)
                        self.assertIsInstance(got, F)
                        self.assertEqual(got, want)
                        self.assertEqual(bridge.distance(other, new), want)
                        comparisons += 2
                    else:
                        with self.assertRaises(ValueError):
                            bridge.distance(new, other)
            # Query unrelated independently built roots as well as shared history.
            for version, dense in rng.sample(versions, 10):
                rebuilt = bridge.build(dense)
                if sum(dense):
                    self.assertEqual(bridge.distance(version, rebuilt), 0)
                    comparisons += 1
        self.assertGreater(comparisons, 9000)
        METRICS["random_branch_updates"] = 2400
        METRICS["exact_random_distance_comparisons"] = comparisons

    def test_exact_minimum_assignment(self):
        rng = random.Random(803)
        for _ in range(150):
            n = rng.randrange(2, 9)
            p = [-1] + [rng.randrange(v) for v in range(1, n)]
            ell = [F(0)] + [F(rng.randrange(1, 8), 2) for _ in range(n - 1)]
            left, right = [0] * n, [0] * n
            units = rng.randrange(1, 8)
            for _ in range(units):
                left[rng.randrange(n)] += 1
                right[rng.randrange(n)] += 1
            bridge = CanopyBridge(TreeGeometry(p, ell))
            a, b = bridge.build(left), bridge.build(right)
            optimum = matching_distance(p, ell, left, right)
            self.assertEqual(bridge.distance(a, b, normalize=False), optimum)
            self.assertEqual(bridge.distance(a, b), optimum / units)

    def test_primal_dual_certificates(self):
        rng = random.Random(98122)
        for _ in range(100):
            n = rng.randrange(2, 80)
            p = [-1] + [rng.randrange(v) for v in range(1, n)]
            ell = [0] + [F(rng.randrange(1, 8), 3) for _ in range(n - 1)]
            left = [F(rng.randrange(1, 10), 3) for _ in range(n)]
            right = [F(rng.randrange(1, 10), 5) for _ in range(n)]
            bridge = CanopyBridge(TreeGeometry(p, ell))
            a, b = bridge.build(left), bridge.build(right)
            phi, flow, objective = dual_certificate(p, ell, left, right)
            self.assertEqual(bridge.distance(a, b), objective)
            for v in range(1, n):
                self.assertLessEqual(abs(phi[v] - phi[p[v]]), ell[v])
                self.assertEqual(bridge.edge_flow(a, b, v), flow[v])

    def test_global_scale_has_constant_work(self):
        n = 4095
        bridge = CanopyBridge(TreeGeometry([-1] + [(v - 1) // 2 for v in range(1, n)],
                                         [0] + [1] * (n - 1)))
        a = bridge.build([1] * n)
        update = UpdateStats()
        b = a.scale_all(F(17, 23), stats=update)
        query = QueryStats()
        self.assertEqual(bridge.distance(a, b, stats=query), 0)
        self.assertEqual(update.total_core_allocations, 0)
        self.assertEqual(update.primitive_intervals, 0)
        self.assertEqual(query.total_visits, 1)
        self.assertIs(a._mass_root.core, b._mass_root.core)

    def test_mass_semantics_and_rejections(self):
        bridge = CanopyBridge(TreeGeometry([-1, 0, 0], [0, 1, 1]))
        zero = bridge.build([0, 0, 0])
        a = bridge.build([0, 1, 0])
        b = bridge.build([0, 0, 2])
        self.assertEqual(bridge.distance(zero, zero, normalize=False), 0)
        self.assertEqual(bridge.distance(a, b), 2)
        with self.assertRaises(ValueError):
            bridge.distance(a, b, normalize=False)
        with self.assertRaises(ValueError):
            bridge.distance(zero, a)
        for action in [lambda: a.set_weight(1, -1),
                       lambda: a.scale_subtree(1, -1),
                       lambda: a.scale_all(-1)]:
            with self.assertRaises(ValueError):
                action()
        with self.assertRaises(TypeError):
            a.set_weight(1, 0.5)
        with self.assertRaises(IndexError):
            a.weight(-1)
        self.assertEqual(a.weights(), (0, 1, 0))
        with self.assertRaises(FrozenInstanceError):
            a.geometry = None

    def test_scrambled_vertex_labels(self):
        p = [3, 4, 3, -1, 3, 0, 4]
        ell = [2, 1, 3, 0, 4, 5, 1]
        bridge = CanopyBridge(TreeGeometry(p, ell, root=3))
        x = [1, 2, 0, 3, 0, 1, 4]
        a = bridge.build(x)
        b = a.scale_subtree(4, F(2, 3)).set_weight(5, 8)
        y = list(map(F, x))
        for v in descendants(p, 4):
            y[v] *= F(2, 3)
        y[5] = F(8)
        self.assertEqual(b.weights(), tuple(y))
        self.assertEqual(bridge.distance(a, b), dense_distance(p, ell, x, y))

    def test_noop_identity(self):
        bridge = CanopyBridge(TreeGeometry([-1, 0, 0], [0, 1, 1]))
        a = bridge.build([1, 0, 3])
        self.assertIs(a.set_weight(0, 1), a)
        self.assertIs(a.scale_subtree(1, 0), a)
        self.assertIs(a.scale_subtree(2, 1), a)
        self.assertIs(a.scale_all(1), a)

    def test_weighted_unifrac_variant(self):
        p = [-1, 0, 0, 1, 1, 2, 2]
        ell = [0, 2, 3, 1, 1, 1, 1]
        bridge = CanopyBridge(TreeGeometry(p, ell))
        x = [0, 0, 0, 1, 1, 1, 1]
        y = [0, 0, 0, 2, 2, 1, 1]
        a, b = bridge.build(x), bridge.build(y)
        self.assertEqual(a.weighted_depth_sum, 14)
        self.assertEqual(b.weighted_depth_sum, 20)
        self.assertEqual(bridge.weighted_unifrac(a, b), F(7, 41))
        root_only = bridge.build([1, 0, 0, 0, 0, 0, 0])
        self.assertEqual(bridge.weighted_unifrac(root_only, root_only.scale_all(3)), 0)
        with self.assertRaises(ValueError):
            bridge.weighted_unifrac(a, a.scale_all(0))

    def test_tree_validation(self):
        invalid = [([], []), ([-1, 2, 1], [0, 1, 1]),
                   ([-1, 1], [0, 1]), ([-1, -1], [0, 1]),
                   ([-1, 0], [0, -1])]
        for parent, lengths in invalid:
            with self.assertRaises(ValueError):
                TreeGeometry(parent, lengths)


if __name__ == "__main__":
    unittest.main()
