"""Independent exact oracles for the ClampIndex research artifact.

Run from the artifact root: python3 tests/test_clampindex.py
Only the standard library and the supplied implementation are required.
"""
from __future__ import annotations

import argparse
import itertools
import json
import random
import sys
import time
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from clampindex import Action, ClampIndex, Stats
from beats_baseline import build, cap, values as beats_values, Work
from applications import cap_to_sum, winsorize

COUNTERS = {"snapshots_checked": 0, "range_checks": 0,
            "branch_operations": 0, "composition_checks": 0}


def apply_spec(action, x):
    y = action.a * x + action.b
    if action.lo is not None:
        y = max(y, action.lo)
    if action.hi is not None:
        y = min(y, action.hi)
    return y


def actions():
    return [Action(), Action(1, 3), Action(2, -1), Action(0, 7),
            Action(1, 0, lo=-1), Action(1, 0, hi=1),
            Action(1, 0, lo=-1, hi=2), Action(2, 1, lo=0, hi=4),
            Action(0, -10, lo=-2, hi=3), Action(3, -2, lo=1, hi=1),
            Action(Fraction(1, 2), Fraction(-1, 3), lo=-2, hi=2),
            Action(2, 0, lo=0, hi=1)]


class ClampIndexTests(unittest.TestCase):
    def check_snapshot(self, tree, xs, exhaustive=False):
        COUNTERS["snapshots_checked"] += 1
        self.assertEqual(list(tree.values()), xs)
        self.assertEqual(tree.count, len(xs))
        self.assertEqual(tree.total, sum(xs))
        self.assertEqual(tree.total_sq, sum(x*x for x in xs))
        tree.validate()
        for i, x in enumerate(xs):
            self.assertEqual(tree.get(i), x)
        ordered = sorted(xs)
        for k in range(len(xs)):
            self.assertEqual(tree.quantile(k), ordered[k])
        for k in {0, len(xs)//2, len(xs)}:
            self.assertEqual(tree.sum_smallest(k), sum(ordered[:k]))
        n = len(xs)
        ranges = ([(l, r) for l in range(n+1) for r in range(l, n+1)]
                  if exhaustive else [(0, n), (n//3, 2*n//3), (n//2, n//2)])
        for l, r in ranges:
            part = xs[l:r]
            COUNTERS["range_checks"] += 1
            self.assertEqual(tree.range_sum(l, r), sum(part))
            self.assertEqual(tree.range_sum_sq(l, r), sum(x*x for x in part))
            thresholds = {-3, 0, 2, Fraction(1, 2)}
            if part:
                thresholds.update([min(part), max(part)])
            for t in thresholds:
                self.assertEqual(tree.range_count_le(l, r, t),
                                 sum(x <= t for x in part))
            if part:
                candidates = range(len(part)) if exhaustive else {0, len(part)//2, len(part)-1}
                for k in candidates:
                    self.assertEqual(tree.range_quantile(l, r, k), sorted(part)[k])

    def test_exhaustive_small_arrays(self):
        for n in range(4):
            for entry in itertools.product((-2, 0, 3), repeat=n):
                xs = list(entry)
                base = ClampIndex.from_values(xs)
                self.check_snapshot(base, xs, exhaustive=True)
                for action in actions():
                    ys = [apply_spec(action, x) for x in xs]
                    transformed = base.transform_all(action)
                    self.check_snapshot(transformed, ys, exhaustive=True)
                    for i in range(n):
                        z = Fraction(7, 3)
                        child = transformed.set(i, z)
                        zs = ys[:]; zs[i] = z
                        self.check_snapshot(child, zs)
                    self.assertEqual(list(base.values()), xs)

    def test_action_composition(self):
        xs = [Fraction(i, 3) for i in range(-12, 13)]
        base = ClampIndex.from_values(xs)
        for first in actions():
            for second in actions():
                child = base.transform_all(first).transform_all(second)
                ys = [apply_spec(second, apply_spec(first, x)) for x in xs]
                self.check_snapshot(child, ys)
                COUNTERS["composition_checks"] += len(xs)
        # Fixed extrema do not prove a clipped-affine action is the identity.
        subtle = ClampIndex.from_values([0, Fraction(1, 2), 1])
        self.assertEqual(list(subtle.transform_all(Action(2, 0, lo=0, hi=1)).values()),
                         [0, 1, 1])

    def test_random_branching_histories(self):
        for seed in range(24):
            rng = random.Random(7919 + seed)
            n = [1, 2, 3, 7, 16, 33][seed % 6]
            xs = [rng.randrange(-20, 21) for _ in range(n)]
            roots = [ClampIndex.from_values(xs)]
            oracle = [xs]
            for step in range(250):
                parent = rng.randrange(len(roots))
                old = roots[parent]; previous = oracle[parent]
                if rng.random() < .54:
                    a = rng.choice([0, 1, 2, Fraction(1, 2), Fraction(3, 2)])
                    b = rng.randrange(-5, 6)
                    lo = rng.choice([None, -8, -2, 0, 4])
                    hi = rng.choice([None, -1, 3, 9])
                    if lo is not None and hi is not None and lo > hi:
                        lo, hi = hi, lo
                    act = Action(a, b, lo=lo, hi=hi)
                    child = old.transform_all(act)
                    ys = [apply_spec(act, x) for x in previous]
                else:
                    i = rng.randrange(n)
                    z = Fraction(rng.randrange(-50, 51), rng.choice([1, 1, 2, 3]))
                    child = old.set(i, z)
                    ys = previous[:]; ys[i] = z
                roots.append(child); oracle.append(ys)
                COUNTERS["branch_operations"] += 1
                self.assertEqual(child.total, sum(ys))
                self.assertEqual(child.total_sq, sum(x*x for x in ys))
                l = rng.randrange(n+1); r = rng.randrange(l, n+1)
                self.assertEqual(child.range_sum(l, r), sum(ys[l:r]))
                if step % 17 == 0:
                    self.check_snapshot(child, ys)
                    historical = rng.randrange(len(roots))
                    self.check_snapshot(roots[historical], oracle[historical])
            for j in range(0, len(roots), 23):
                self.check_snapshot(roots[j], oracle[j])

    def test_noninvertible_history_and_replacement(self):
        xs = list(range(-20, 21))
        root = ClampIndex.from_values(xs)
        all_same = root.transform_all(Action(0, 2))
        child = all_same.set(17, 100)
        ys = [2] * len(xs); ys[17] = 100
        self.check_snapshot(child, ys, exhaustive=True)
        recapped = child.transform_all(Action(1, -1, lo=0, hi=7))
        zs = [min(7, max(0, x-1)) for x in ys]
        self.check_snapshot(recapped, zs)
        self.assertEqual(list(root.values()), xs)
        self.assertEqual(list(all_same.values()), [2]*len(xs))

    def test_deep_avl_paths_and_read_only_queries(self):
        rng = random.Random(4381)
        xs = list(range(1024)); rng.shuffle(xs)
        roots = [ClampIndex.from_values(xs)]
        oracle = [xs]
        for step in range(600):
            j = rng.randrange(len(roots)); old = roots[j]; previous = oracle[j]
            if step % 5 == 0:
                act = Action(rng.choice([1, 2]), rng.randrange(-10, 11), lo=111, hi=777)
                child = old.transform_all(act)
                ys = [apply_spec(act, x) for x in previous]
            else:
                i = rng.randrange(len(xs)); z = rng.randrange(-2000, 3000)
                child = old.set(i, z)
                ys = previous[:]; ys[i] = z
            roots.append(child); oracle.append(ys)
            COUNTERS["branch_operations"] += 1
            if step % 100 == 0:
                self.check_snapshot(child, ys)
        root = roots[-1]; ys = oracle[-1]; stats = Stats()
        self.assertEqual(root.get(37, stats=stats), ys[37])
        self.assertEqual(root.range_sum(117, 903, stats=stats), sum(ys[117:903]))
        self.assertEqual(root.range_sum_sq(3, 1015, stats=stats), sum(x*x for x in ys[3:1015]))
        self.assertEqual(root.range_count_le(11, 997, 417, stats=stats),
                         sum(x <= 417 for x in ys[11:997]))
        self.assertEqual(root.range_quantile(17, 1011, 333, stats=stats), sorted(ys[17:1011])[333])
        self.assertEqual(root.sum_smallest(711, stats=stats), sum(sorted(ys)[:711]))
        self.assertEqual(stats.hist_allocations, 0)
        self.assertEqual(stats.outer_allocations, 0)

    def test_empty_and_errors(self):
        empty = ClampIndex.from_values([])
        self.check_snapshot(empty, [], exhaustive=True)
        self.assertEqual(empty.transform_all(Action(0, 3)).count, 0)
        for fn in [lambda: empty.get(0), lambda: empty.set(0, 2),
                   lambda: empty.quantile(0), lambda: empty.range_quantile(0, 0, 0)]:
            with self.assertRaises((IndexError, ValueError)):
                fn()
        for fn in [lambda: Action(-1), lambda: Action(1, 0, lo=3, hi=2)]:
            with self.assertRaises(ValueError):
                fn()
        root = ClampIndex.from_values([1, 2, 3])
        for fn in [lambda: root.set(-1, 7), lambda: root.get(3),
                   lambda: root.range_sum(-1, 2), lambda: root.range_sum(2, 1),
                   lambda: root.range_count_le(0, 4, 9), lambda: root.quantile(3),
                   lambda: root.sum_smallest(4), lambda: root.range_quantile(0, 2, 2)]:
            with self.assertRaises((IndexError, ValueError)):
                fn()
        self.check_snapshot(root, [1, 2, 3])

    def test_beats_replay_baseline(self):
        n, q = 256, 24
        xs = [v for i in range(1, n//2+1) for v in (-i, q+i)]
        old = build(xs)
        fast = ClampIndex.from_values(xs)
        for ceiling in range(1, q+1):
            w = Work(); reference = cap(old, ceiling, w)
            ys = [min(x, ceiling) for x in xs]
            self.assertEqual(beats_values(reference), ys)
            self.assertEqual(reference.total, sum(ys))
            self.assertEqual(w.visits, n-1)
            self.assertEqual(fast.transform_all(Action(hi=ceiling)).total, sum(ys))
        self.assertEqual(beats_values(old), xs)
        self.assertEqual(list(fast.values()), xs)

    def test_exact_budget_cap_and_winsorization(self):
        for xs in [[7], [2, 2, 2], [-4, -1, 0, 3, 11], [0, 10, 30, 100]]:
            tree = ClampIndex.from_values(xs)
            for action in [Action(), Action(3, -7, lo=-2, hi=55)]:
                parent = tree.transform_all(action)
                current = [apply_spec(action, x) for x in xs]
                for decrement in [0, 1, Fraction(1, 3), 10, 1000]:
                    target = sum(current)-decrement
                    ceiling, child = cap_to_sum(parent, target)
                    self.assertEqual(child.total, target)
                    self.assertEqual(child.values(), [min(x, ceiling) for x in current])
                    self.assertEqual(parent.values(), current)
                    if decrement == 0:
                        self.assertEqual(ceiling, max(current))
                for lo in range(len(xs)):
                    for hi in range(lo, len(xs)):
                        child = winsorize(parent, lo, hi)
                        a, b = sorted(current)[lo], sorted(current)[hi]
                        self.assertEqual(child.values(), [min(b, max(a, x)) for x in current])
        rng = random.Random(337)
        parent = ClampIndex.from_values([rng.randrange(-100, 100) for _ in range(257)])
        for _ in range(100):
            target = parent.total-Fraction(rng.randrange(1, 50000), 7)
            ceiling, child = cap_to_sum(parent, target)
            self.assertEqual(child.total, target)
            self.assertEqual(child.values(), [min(x, ceiling) for x in parent.values()])
        with self.assertRaises(ValueError):
            cap_to_sum(ClampIndex.from_values([]), 0)
        with self.assertRaises(ValueError):
            cap_to_sum(ClampIndex.from_values([1, 2]), 4)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    start = time.perf_counter()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(ClampIndexTests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    report = {"status": "passed" if result.wasSuccessful() else "failed",
              "tests": result.testsRun, "failures": len(result.failures),
              "errors": len(result.errors), "elapsed_seconds": time.perf_counter()-start,
              "python": sys.version, **COUNTERS}
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
    sys.exit(0 if result.wasSuccessful() else 1)
