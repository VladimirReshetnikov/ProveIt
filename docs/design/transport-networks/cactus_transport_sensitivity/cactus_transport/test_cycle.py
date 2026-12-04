"""Exact independent checks of sparse cycle queries and transfer profiles."""

from itertools import product
from random import Random
import unittest

try:
    from .cycle import Cycle
except ImportError:  # Running the file directly
    from cycle import Cycle


def dense_cost(weights, levels, changes):
    running = 0
    adjusted = []
    for i, level in enumerate(levels):
        running += changes.get(i, 0)
        adjusted.append(level + running)
    # A minimum occurs at a data level. No median-selection code is shared.
    return min(sum(w * abs(a - c) for w, a in zip(weights, adjusted)) for c in adjusted)


def eval_profile(profile, t):
    value, slope, jumps = profile
    return value + slope * t + sum(
        dw * (max(0, t - x) - max(0, -x)) for x, dw in jumps
    )


class CycleTests(unittest.TestCase):
    def test_exhaustive_small_profiles(self):
        for m in (2, 3, 4):
            for levels in product((-1, 0, 1), repeat=m):
                for weights in product((1, 2), repeat=m):
                    cycle = Cycle(weights, levels)
                    for sink in range(m):
                        for source in range(m):
                            profile = cycle.profile(sink, source)
                            for t in (-4, -1, 0, 1, 4):
                                changes = {} if source == sink else {source: t, sink: -t}
                                self.assertEqual(eval_profile(profile, t), dense_cost(weights, levels, changes))

    def test_sparse_queries(self):
        rng = Random(120303)
        for m in (3, 4, 5, 8, 9, 27, 64, 129):
            for _ in range(10):
                weights = [rng.randint(1, 2**30) for _ in range(m)]
                levels = [rng.randint(-15, 15) for _ in range(m)]
                cycle = Cycle(weights, levels)
                for _ in range(15):
                    vertices = rng.sample(range(m), rng.randint(1, m))
                    changes = {v: rng.randint(-2**50, 2**50) for v in vertices}
                    changes[vertices[0]] -= sum(changes.values())
                    self.assertEqual(cycle.cost(changes), dense_cost(weights, levels, changes))
                    a, b = rng.sample(range(m), 2)
                    profile = cycle.profile(b, a)
                    for t in (-2**75, -5, 0, 3, 2**75):
                        self.assertEqual(eval_profile(profile, t), dense_cost(weights, levels, {a:t, b:-t}))

    def test_validate(self):
        cycle = Cycle((1, 2, 3), (0, 1, 2))
        for changes in ({0: 1}, {3: 0}, {0: 0.5, 1: -0.5}):
            with self.assertRaises(ValueError):
                cycle.cost(changes)


if __name__ == "__main__":
    unittest.main()
