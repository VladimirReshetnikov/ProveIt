"""Deterministic behavioral, persistence, and proof-obligation checks.

Run from the artifact root: python3 -m unittest discover -s tests -v
"""
import itertools
import random
import sys
import unittest
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from turnovertree import TurnoverTree, ancestor_budget


def oracle(values, k):
    return tuple(sorted(sorted(range(len(values)), key=lambda i: (values[i], i))[:k]))


class TestTurnoverTree(unittest.TestCase):
    def assert_state(self, v, values, k, full=True):
        expected = oracle(values, k)
        self.assertEqual(v.selected(), expected)
        self.assertEqual(v.selected_sum, sum(values[i] for i in expected))
        self.assertEqual([v.priority(i) for i in range(v.n)], values)
        self.assertEqual([v.select_id(i) for i in range(k)], list(expected))
        self.assertEqual([v.rank(i) for i in range(v.n+1)],
                         [sum(x < i for x in expected) for i in range(v.n+1)])
        if full:
            v.validate()

    def check_change(self, old, change, values, k):
        self.assert_state(change.version, values, k)
        old_set, new_set = set(old.selected()), set(oracle(values, k))
        self.assertEqual(set(change.entered), new_set-old_set)
        self.assertEqual(set(change.left), old_set-new_set)
        self.assertEqual(len(change.entered), len(set(change.entered)))
        self.assertEqual(len(change.left), len(set(change.left)))

    def test_exhaustive_small_arrays_and_ties(self):
        # Exhausts every ternary array through length 4 and every quota,
        # every nonempty interval, two actions, and both repair backends.
        for n in range(1, 5):
            for a in itertools.product((-1, 0, 1), repeat=n):
                a = list(a)
                for k in range(n+1):
                    v = TurnoverTree.build(a, k)
                    for lo in range(n):
                        for hi in range(lo+1, n+1):
                            for slope, shift in ((1, 2), (2, -1)):
                                expected = [slope*x+shift if lo <= i < hi else x
                                            for i, x in enumerate(a)]
                                for backend in ("swap", "batch"):
                                    z = v.affine(lo, hi, slope, shift, backend)
                                    self.check_change(v, z, expected, k)
                                    self.assertEqual(z.work.exchanges, len(z.entered))
                    self.assert_state(v, a, k)

    def test_random_branching_rational_transactions(self):
        rng = random.Random(20261203)
        for backend in ("swap", "batch"):
            for n in (1, 3, 8, 17, 64, 127):
                a = [Q(rng.randrange(-20, 21)) for _ in range(n)]
                k = rng.randrange(n+1)
                versions = [(TurnoverTree.build(a, k), a, k)]
                for step in range(160):
                    old, a, k = rng.choice(versions)
                    choice = rng.randrange(4)
                    if choice == 0:
                        new_k = rng.randrange(n+1)
                        z, expected = old.resize(new_k, backend), a[:]
                    elif choice == 1:
                        i, value = rng.randrange(n), Q(rng.randrange(-20, 21), 3)
                        expected = a[:]
                        expected[i] = value
                        z, new_k = old.assign(i, value, backend), k
                    else:
                        actions = []
                        expected = a[:]
                        for _ in range(rng.randrange(1, 5)):
                            lo = rng.randrange(n+1)
                            hi = rng.randrange(lo, n+1)
                            slope = Q(rng.randrange(1, 5), rng.randrange(1, 5))
                            shift = Q(rng.randrange(-5, 6), 2)
                            actions.append((lo, hi, slope, shift))
                            expected[lo:hi] = [slope*x+shift for x in expected[lo:hi]]
                        z, new_k = old.actions(actions, backend), k
                    self.check_change(old, z, expected, new_k)
                    versions.append((z.version, expected, new_k))
                    self.assert_state(old, a, k)
                # Replay checks every retained branch, including pre-action values.
                for v, a, k in versions:
                    self.assert_state(v, a, k)

    def test_global_action_constant_allocations(self):
        for n in (1, 3, 1024, 4097):
            v = TurnoverTree.build(list(range(n)), n//2)
            for backend in ("swap", "batch"):
                z = v.affine(0, n, 3, -7, backend)
                self.assertEqual(z.work.nodes, 1)
                self.assertEqual(z.work.exchanges, 0)
                self.assertIs(z.version.root.view, v.root.view)

    def test_atomic_cancellation_has_no_intermediate_repair(self):
        n = 1024
        v = TurnoverTree.build(list(range(n)), n//2)
        for backend in ("swap", "batch"):
            z = v.actions([(0, n//2, 1, n*4), (0, n//2, 1, -n*4)], backend)
            self.assertEqual(z.entered, ())
            self.assertEqual(z.left, ())
            self.assertEqual(z.work.repair_visits, 0)
            self.assert_state(z.version, list(range(n)), n//2)

    def test_ancestor_budget_all_small_subsets(self):
        for n in (1, 2, 4, 8, 16):
            for d in range(1, min(n, 5)+1):
                for leaves in itertools.combinations(range(n), d):
                    nodes = set()
                    for i in leaves:
                        j = n+i
                        while j:
                            nodes.add(j)
                            j //= 2
                    self.assertLessEqual(len(nodes), ancestor_budget(n, d))

    def test_batch_full_replacement_and_sparse_classes(self):
        for n in (33, 64, 129, 512):
            for k in (0, 1, 2, n//2, n-1, n):
                a = list(range(n))
                v = TurnoverTree.build(a, k)
                z = v.affine(0, k, 1, n*2, "batch")
                a[:k] = [x+n*2 for x in a[:k]]
                self.check_change(v, z, a, k)
                self.assertEqual(len(z.entered), min(k, n-k))

    def test_rejection_and_failure_atomicity(self):
        v = TurnoverTree.build([2, 1, 3], 1)
        for actions in ([(0, 3, 0, 1)], [(0, 3, -1, 0)], [(-1, 2, 1, 0)],
                        [(0, 2, 2, 0), (0, 4, 1, 0)]):
            with self.assertRaises(ValueError):
                v.actions(actions)
        self.assert_state(v, [2, 1, 3], 1)
        self.assertIs(v.fork(), v)


if __name__ == "__main__":
    unittest.main()
