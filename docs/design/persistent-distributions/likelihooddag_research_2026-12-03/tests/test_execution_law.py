"""Independent symbolic execution of the real sample() control flow.

Unlike the closed-form reverse-law test, this explores actual random calls,
including the binary terminal selector and alias table's bucket decisions.
"""
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import random
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import likelihooddag as ld


class NeedChoice(Exception):
    def __init__(self, choices):
        self.choices = choices


class Choices:
    def __init__(self, path):
        self.path = path
        self.used = 0

    def choose(self, outcomes):
        if len(outcomes) == 1:
            return outcomes[0][0]
        if self.used == len(self.path):
            raise NeedChoice(outcomes)
        result = self.path[self.used]
        self.used += 1
        return result

    def randrange(self, n):
        return self.choose([(i, F(1, n)) for i in range(n)])

    def coin(self, p, rng):
        assert rng is self
        if p == 0:
            return False
        if p == 1:
            return True
        assert 0 < p < 1
        return self.choose([(False, 1-p), (True, p)])


def execution_law(index, threshold):
    pending = [((), F(1))]
    law = defaultdict(F)
    executions = 0
    while pending:
        path, weight = pending.pop()
        choices = Choices(path)
        with patch.object(ld, "_coin", choices.coin):
            try:
                outcome = index.sample(threshold, choices)
            except NeedChoice as request:
                for value, probability in request.choices:
                    pending.append((path + (value,), weight * probability))
            else:
                law[outcome] += weight
                executions += 1
    return [law[i] for i in range(1 << index.height)], executions


def target(p, q, threshold):
    p_total, q_total = sum(p), sum(q)
    raw = [max(F(x)/p_total - threshold*F(y)/q_total, 0)
           for x, y in zip(p, q)]
    total = sum(raw)
    return [x/total for x in raw] if total else None


class ExecutionLawTests(unittest.TestCase):
    def test_independently_rebuilt_proportional(self):
        arena = ld.Arena()
        p = arena.build([1, 3, 0, 2])
        q = arena.build([17, 51, 0, 34])
        self.assertEqual(p.core, q.core)
        compiled = ld.LikelihoodIndex(p, q)
        self.assertEqual(compiled.stats["states"], 1)
        actual, _ = execution_law(compiled, F(1, 3))
        self.assertEqual(actual, [F(1, 6), F(1, 2), F(0), F(1, 3)])

    def test_relative_mass_is_in_state_key(self):
        arena = ld.Arena()
        p, q = [1, 2, 2, 4], [2, 1, 2, 1]
        index = ld.LikelihoodIndex(arena.build(p), arena.build(q))
        states = [s for s in index.states if s.height == 1]
        self.assertEqual({s.lam for s in states}, {F(2, 5), F(4, 7)})
        self.assertEqual(index.h(1), F(1, 3))
        law, _ = execution_law(index, F(1))
        self.assertEqual(law, [F(0), F(1, 6), F(0), F(5, 6)])

    def test_actual_sampler_control_flow(self):
        rng = random.Random(73419)
        fixtures = [
            ([1, 2, 1, 2], [2, 1, 2, 1]),
            ([0, 1, 2, 0], [3, 0, 0, 4]),
            ([3, 1, 3, 1, 4, 3, 1, 4],
             [1, 3, 1, 3, 4, 1, 3, 4]),
            ([1, 4, 0, 2], [2, 1, 3, 0]),
        ]
        for _ in range(28):
            p = [rng.randrange(5) for _ in range(4)]
            q = [rng.randrange(5) for _ in range(4)]
            if sum(p) and sum(q):
                fixtures.append((p, q))
        checked = 0
        for p, q in fixtures:
            arena = ld.Arena()
            index = ld.LikelihoodIndex(arena.build(p), arena.build(q))
            for t in (F(0), F(1, 3), F(1), F(5, 3)):
                expected = target(p, q, t)
                if expected is None:
                    with self.assertRaises(ValueError):
                        index.sample(t, random.Random(0))
                else:
                    actual, _ = execution_law(index, t)
                    self.assertEqual(actual, expected, (p, q, t))
                    checked += 1
        self.assertGreater(checked, 70)

    def test_old_index_survives_later_edits(self):
        arena = ld.Arena()
        p = arena.build([1, 2, 3, 4])
        q = arena.build([4, 3, 2, 1])
        old = ld.LikelihoodIndex(p, q)
        before = execution_law(old, F(3, 4))[0]
        newer = arena.assign(arena.scale_range(p, 0, 3, F(7, 5)), 2, 19)
        ld.LikelihoodIndex(newer, q)
        self.assertEqual(execution_law(old, F(3, 4))[0], before)

    def test_tiny_residual_does_not_add_coordinate_rejection(self):
        arena = ld.Arena()
        p = arena.repeat(arena.build([1, 2]), 20)
        q = arena.repeat(arena.build([2, 1]), 20)
        index = ld.LikelihoodIndex(p, q)
        t = F(2) - F(1, 10**40)
        self.assertEqual(index.h(t), F(1, 3 * 10**40))
        for _ in range(5):
            self.assertEqual(index.sample(t, random.Random(123)) % 2, 1)
            self.assertEqual(index.last_sample["backwards_steps"] +
                             index.last_sample["suffix_steps"], 21)


if __name__ == "__main__":
    unittest.main(verbosity=2)

