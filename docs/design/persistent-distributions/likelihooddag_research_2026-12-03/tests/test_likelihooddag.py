"""Exact small-model tests. Coordinate enumeration occurs only here."""

import itertools
from pathlib import Path
import random
import sys
import unittest
from fractions import Fraction as F

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from likelihooddag import AliasTable, Arena, LikelihoodIndex


def dense_law(p, q, t):
    ps, qs = sum(p), sum(q)
    weights = [max(F(x, ps) - t * F(y, qs), 0) for x, y in zip(p, q)]
    total = sum(weights)
    return total, ([x / total for x in weights] if total else None)


def exact_sampler_law(index, t):
    """Enumerate the *actual* terminal/reverse-path/suffix sampling law."""
    total = index.h(t)
    if not total:
        return None
    result = [F(0)] * (1 << index.height)

    def prefixes(sid):
        if sid == index.root:
            yield (), F(1)
            return
        state = index.states[sid]
        for eid in state.incoming:
            edge = index.edges[eid]
            conditional = (index.states[edge.parent].flow * edge.probability /
                           state.flow)
            for bits, probability in prefixes(edge.parent):
                yield bits + (edge.bit,), probability * conditional

    def suffixes(core):
        node = index.arena.nodes[core]
        if not node.height:
            yield (), F(1)
            return
        for bit, probability, child in (
                (0, node.p_left, node.left),
                (1, 1 - node.p_left, node.right)):
            if probability:
                for tail, p in suffixes(child):
                    yield (bit,) + tail, probability * p

    for terminal in index.terminals:
        weight = max(terminal.p - t * terminal.q, 0)
        if not weight:
            continue
        core = index.states[terminal.state].terminal_core
        for prefix, pp in prefixes(terminal.state):
            for suffix, sp in suffixes(core):
                coordinate = 0
                for bit in prefix + suffix:
                    coordinate = 2 * coordinate + bit
                result[coordinate] += weight / total * pp * sp
    return result


class LikelihoodTests(unittest.TestCase):
    def assert_law(self, p, q, thresholds=(F(0), F(1, 2), F(1), F(2))):
        arena = Arena()
        index = LikelihoodIndex(arena.build(p), arena.build(q))
        for t in thresholds:
            mass, law = dense_law(p, q, t)
            self.assertEqual(index.h(t), mass)
            self.assertEqual(exact_sampler_law(index, t), law)
        return index

    def test_exhaustive_small_distributions(self):
        cases = 0
        for n, alphabet in ((2, range(3)), (4, range(2))):
            arrays = [x for x in itertools.product(alphabet, repeat=n) if sum(x)]
            for p in arrays:
                for q in arrays:
                    self.assert_law(p, q)
                    cases += 1
        self.assertEqual(cases, 289)

    def test_rational_inputs_and_equality_thresholds(self):
        p = [F(1, 7), F(2, 5), F(3, 11), F(4, 13)]
        q = [F(5, 17), 0, F(7, 19), F(8, 23)]
        thresholds = [F(0), F(1), F(10)]
        thresholds += [F(x * sum(q), y * sum(p))
                       for x, y in zip(p, q) if y]
        self.assert_law(p, q, thresholds)

    def test_shared_core_at_root(self):
        arena = Arena()
        p = arena.build([1, 3, 0, 2])
        q = arena.scale(p, F(17, 11))
        index = LikelihoodIndex(p, q)
        self.assertEqual(index.stats["states"], 1)
        self.assertEqual(index.h(F(1, 3)), F(2, 3))
        self.assertEqual(index.h(1), 0)
        self.assertEqual(exact_sampler_law(index, F(1, 3)),
                         [F(1, 6), F(1, 2), F(0), F(1, 3)])

    def test_single_coordinate(self):
        arena = Arena()
        index = LikelihoodIndex(arena.leaf(7), arena.leaf(F(11, 3)))
        self.assertEqual(index.h(F(3, 4)), F(1, 4))
        self.assertEqual(index.sample(F(3, 4), random.Random(1)), 0)
        self.assertEqual(index.last_sample,
                         {"terminal_steps": 0, "backwards_steps": 0,
                          "suffix_steps": 0})

    def test_parallel_edges_and_reverse_bits(self):
        arena = Arena()
        p = arena.repeat(arena.build([1, 2]), 4)
        q = arena.repeat(arena.build([2, 1]), 4)
        index = LikelihoodIndex(p, q)
        root = index.states[index.root]
        first, second = [index.edges[e] for e in root.outgoing]
        self.assertEqual(first.child, second.child)
        self.assertNotEqual(first.bit, second.bit)
        self.assertEqual(exact_sampler_law(index, 1),
                         [F(0), F(1, 16)] * 16)
        rng = random.Random(54321)
        samples = [index.sample(1, rng) for _ in range(300)]
        self.assertTrue(all(x % 2 == 1 for x in samples))
        self.assertEqual(set(samples), set(range(1, 32, 2)))
        self.assertEqual(index.last_sample["backwards_steps"] +
                         index.last_sample["suffix_steps"], 5)

    def test_indegree_larger_than_two(self):
        index = self.assert_law(
            [3, 1, 3, 1, 4, 3, 1, 4, 2, 1, 2, 2, 3, 1, 3, 1],
            [3, 2, 2, 3, 3, 3, 3, 2, 3, 1, 3, 3, 1, 1, 3, 1])
        self.assertGreater(index.stats["max_indegree"], 2)
        for state in index.states:
            if state.reverse_alias:
                table = state.reverse_alias
                n = len(table.prob)
                actual = [F(0)] * n
                for i in range(n):
                    actual[i] += table.prob[i] / n
                    actual[table.alias[i]] += (1 - table.prob[i]) / n
                expected = []
                for eid in state.incoming:
                    edge = index.edges[eid]
                    expected.append(index.states[edge.parent].flow *
                                    edge.probability / state.flow)
                self.assertEqual(actual, expected)

    def test_alias_table_exact_law(self):
        for weights in ([1], [1, 1], [1, 2, 17, 3, 5],
                        [F(1, 7), F(3, 11), F(5, 19)]):
            table = AliasTable(weights)
            n = len(weights)
            actual = [F(0)] * n
            for i in range(n):
                actual[i] += table.prob[i] / n
                actual[table.alias[i]] += (1 - table.prob[i]) / n
            self.assertEqual(actual, [F(x, sum(weights)) for x in weights])

    def test_branching_edits_preserve_history(self):
        arena, rng = Arena(), random.Random(20261203)
        initial = [F(rng.randrange(6)) for _ in range(16)]
        versions = [(arena.build(initial), initial)]
        for _ in range(160):
            old, dense = rng.choice(versions)
            dense = dense.copy()
            if rng.randrange(2):
                lo, hi = sorted((rng.randrange(17), rng.randrange(17)))
                factor = F(rng.randrange(4), rng.randrange(1, 4))
                new = arena.scale_range(old, lo, hi, factor)
                dense[lo:hi] = [x * factor for x in dense[lo:hi]]
            else:
                i, value = rng.randrange(16), F(rng.randrange(7), 3)
                new = arena.assign(old, i, value)
                dense[i] = value
            versions.append((new, dense))
            self.assertEqual(new.total, sum(dense))
        for handle, dense in versions:
            self.assertEqual([arena.get(handle, i) for i in range(16)], dense)
            for _ in range(4):
                lo, hi = sorted((rng.randrange(17), rng.randrange(17)))
                self.assertEqual(arena.range_mass(handle, lo, hi), sum(dense[lo:hi]))
        positive = [(w, d) for w, d in versions if w.total]
        for _ in range(24):
            (p, pd), (q, qd) = rng.sample(positive, 2)
            index = LikelihoodIndex(p, q)
            for t in (F(0), F(2, 3), F(1), F(3)):
                mass, law = dense_law(pd, qd, t)
                self.assertEqual(index.h(t), mass)
                self.assertEqual(exact_sampler_law(index, t), law)

    def test_compressed_huge_domain(self):
        arena = Arena()
        p = arena.repeat(arena.build([1, 2]), 35)
        q = arena.repeat(arena.build([2, 1]), 35)
        index = LikelihoodIndex(p, q)
        self.assertEqual(p.length, 1 << 36)
        self.assertLess(index.stats["states"], 40)
        self.assertEqual(index.h(1), F(1, 3))
        rng = random.Random(17)
        for _ in range(100):
            x = index.sample(1, rng)
            self.assertTrue(0 <= x < p.length and x % 2 == 1)

    def test_invalid_and_zero_residual(self):
        arena = Arena()
        with self.assertRaises(ValueError):
            arena.build([1, 2, 3])
        with self.assertRaises(ValueError):
            arena.build([1, -1])
        with self.assertRaises(ValueError):
            LikelihoodIndex(arena.build([0, 0]), arena.build([1, 1]))
        with self.assertRaises(ValueError):
            LikelihoodIndex(arena.build([1, 1]), Arena().build([1, 1]))
        p = arena.build([1, 1])
        index = LikelihoodIndex(p, p)
        with self.assertRaises(ValueError):
            index.h(-1)
        with self.assertRaises(ValueError):
            index.sample(1)
        with self.assertRaises(IndexError):
            arena.assign(p, 2, 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
