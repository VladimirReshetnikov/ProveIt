"""Exact rational frontier, endpoint-tie, persistence, and work checks."""

import itertools
import random
import sys
import unittest
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from frontier import Frontier
from turnovertree import TurnoverTree, Work


def oracle(values, k, lo, hi, scale):
    scaled = [Q(x)/scale if lo <= i < hi else Q(x)
              for i, x in enumerate(values)]
    selected = tuple(sorted(sorted(range(len(values)),
                                   key=lambda i: (scaled[i], i))[:k]))
    return scaled, selected


class TestFrontier(unittest.TestCase):
    def assert_query(self, f, values, scale):
        scaled, expected = oracle(values, f.base.k, f.lo, f.hi, scale)
        handle = f.sample(scale)
        self.assertEqual(handle.size, f.base.k)
        self.assertEqual(handle.selected(), expected)
        work = Work()
        version = f.full_version(scale, work=work)
        self.assertEqual(version.selected(), expected)
        self.assertEqual([version.priority(i) for i in range(version.n)], scaled)
        self.assertEqual(version.selected_sum, sum(scaled[i] for i in expected))
        self.assertEqual(work.exchanges, 0)
        self.assertEqual(work.repair_visits, 0)
        version.validate()
        return handle, version

    def test_exhaustive_small_positive_arrays_including_ties(self):
        # Includes coincident ratios and both sides of the key tie rule.
        for n in range(1, 5):
            for values in itertools.product((1, 2), repeat=n):
                for k in range(n+1):
                    base = TurnoverTree.build(values, k)
                    for lo in range(n+1):
                        for hi in range(lo, n+1):
                            f = Frontier.build(base, lo, hi, check_positive=True)
                            expected_d = min(k, n-k, hi-lo, n-(hi-lo))
                            self.assertEqual(f.transitions, expected_d)
                            self.assertEqual(f.work.exchanges, expected_d)
                            scales = {Q(1, 3), Q(1), Q(3), *f.breakpoints}
                            for scale in scales:
                                self.assert_query(f, values, scale)
                    base.validate()

    def test_exact_breakpoints_and_both_open_sides(self):
        rng = random.Random(607413)
        for _ in range(70):
            n = rng.randrange(2, 25)
            values = [Q(rng.randrange(1, 80), rng.randrange(1, 12)) for _ in range(n)]
            k = rng.randrange(n+1)
            lo, hi = sorted((rng.randrange(n+1), rng.randrange(n+1)))
            base = TurnoverTree.build(values, k)
            f = Frontier.build(base, lo, hi)
            distinct = sorted(set(f.breakpoints))
            scales = [Q(1), Q(1, 1000), Q(1000)] + distinct
            if distinct:
                scales += [distinct[0]/2, distinct[-1]*2]
                scales += [(a+b)/2 for a, b in zip(distinct, distinct[1:])]
            retained = [self.assert_query(f, values, scale) for scale in scales]
            self.assertEqual([base.priority(i) for i in range(n)], values)
            self.assertEqual(f.sample(1).selected(), base.selected())
            base.validate()
            for handle, version in retained:
                self.assertEqual(handle.selected(), version.selected())

    def test_lazy_ancestor_tags_and_retained_branches(self):
        values = [Q(i*i+3, 5) for i in range(33)]
        initial = TurnoverTree.build(values, 15)
        base = initial.affine(0, 33, 3, 2).version
        base = base.affine(5, 27, Q(2, 3), 1).version
        expected = [((3*x+2)*Q(2, 3)+1 if 5 <= i < 27 else 3*x+2)
                    for i, x in enumerate(values)]
        f = Frontier.build(base, 9, 23, check_positive=True)
        retained = [self.assert_query(f, expected, scale)
                    for scale in (Q(1, 17), Q(1), Q(7), *f.breakpoints)]
        branch = base.affine(2, 31, 2, 5).version
        branch.validate()
        self.assertEqual([initial.priority(i) for i in range(33)], values)
        self.assertEqual([base.priority(i) for i in range(33)], expected)
        for handle, version in retained:
            self.assertEqual(handle.selected(), version.selected())
            version.validate()

    def test_work_is_transition_sensitive(self):
        for n in (64, 256, 1024, 4096):
            k = 3
            base = TurnoverTree.build(list(range(1, n+1)), k)
            f = Frontier.build(base, n//4, 3*n//4)
            height = (n-1).bit_length()
            d = min(k, n-k, n//2)
            self.assertEqual(f.transitions, d)
            self.assertLessEqual(f.work.nodes, 2*d*(height+1))
            self.assertLessEqual(f.work.range_visits, 30*(d+1)*(height+1))
            for scale in (Q(1, 100), Q(1), Q(100)):
                work = Work()
                f.full_version(scale, work=work)
                self.assertEqual(work.repair_visits, 0)
                self.assertLessEqual(work.nodes, 12*(height+1))

    def test_invalid_inputs_and_optional_full_check(self):
        base = TurnoverTree.build([1, 2, 3], 1)
        for interval in ((-1, 2), (0, 4), (2, 1)):
            with self.assertRaises(ValueError):
                Frontier.build(base, *interval)
        f = Frontier.build(base, 1, 3)
        for scale in (0, -1):
            with self.assertRaises(ValueError):
                f.sample(scale)
        with self.assertRaises(TypeError):
            f.sample(1.5)
        with self.assertRaises(ValueError):
            Frontier.build(TurnoverTree.build([-1, 2, 3], 1), 1, 3,
                           check_positive=True)
        with self.assertRaises(TypeError):
            Frontier.build(TurnoverTree.build([1.0, 2.0, 3.0], 1), 1, 3,
                           check_positive=True)


if __name__ == "__main__":
    unittest.main()
