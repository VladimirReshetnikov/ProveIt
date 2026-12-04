"""Independent structural/core tests; run: python -m unittest test_context_rope."""

from __future__ import annotations

import random
import unittest
from dataclasses import dataclass

from context_rope import Rope, Stats


@dataclass(frozen=True)
class SumSummary:
    n: int
    total: int


class AffineSumPolicy:
    """Small elementwise policy used to isolate AVL errors from scan algebra."""

    def identity_tag(self): return (1, 0)
    def is_identity(self, tag): return tag == (1, 0)
    def leaf_summary(self, value): return SumSummary(1, value)
    def combine(self, a, b): return SumSummary(a.n + b.n, a.total + b.total)
    def apply_summary(self, tag, s):
        a, b = tag
        return SumSummary(s.n, a * s.total + b * s.n)
    def apply_value(self, tag, value): return tag[0] * value + tag[1]
    def compose(self, new, old, length):
        return (new[0] * old[0], new[0] * old[1] + new[1])
    def restrict(self, tag, left, right): return tag, tag
    def reverse_summary(self, s): return s
    def reverse_tag(self, tag, original_input_summary): return tag


@dataclass(frozen=True)
class MinSummary:
    n: int
    total: int
    first: int
    last: int


class PrefixMinPolicy:
    """Independent nonlocal policy; modes I, P, S, C are 0, 1, 2, 3."""

    @staticmethod
    def meet(a, b):
        return b if a is None else a if b is None else min(a, b)

    def identity_tag(self): return (0, None)
    def is_identity(self, tag): return tag == (0, None)
    def leaf_summary(self, value): return MinSummary(1, value, value, value)
    def combine(self, a, b):
        return MinSummary(a.n + b.n, min(a.total, b.total), a.first, b.last)
    def apply_summary(self, tag, s):
        mode, c = tag
        total = self.meet(c, s.total)
        first = self.meet(c, s.total if mode in (2, 3) else s.first)
        last = self.meet(c, s.total if mode in (1, 3) else s.last)
        return MinSummary(s.n, total, first, last)
    def apply_value(self, tag, value): return self.meet(tag[1], value)
    def compose(self, new, old, length):
        return (new[0] | old[0], self.meet(new[1], old[1]))
    def restrict(self, tag, left, right):
        mode, c = tag
        if mode == 0: return tag, tag
        if mode == 1: return tag, (1, self.meet(c, left.total))
        if mode == 2: return (2, self.meet(c, right.total)), tag
        total = self.meet(c, min(left.total, right.total))
        return (3, total), (3, total)
    def reverse_summary(self, s):
        return MinSummary(s.n, s.total, s.last, s.first)
    def reverse_tag(self, tag, original_input_summary):
        mode, clamp = tag
        return (((mode & 1) << 1) | ((mode & 2) >> 1), clamp)


def min_action(xs, tag):
    mode, clamp = tag
    if not xs:
        return []
    out = list(xs)
    if mode & 1:
        for i in range(1, len(out)):
            out[i] = min(out[i], out[i - 1])
    if mode & 2:
        for i in range(len(out) - 2, -1, -1):
            out[i] = min(out[i], out[i + 1])
    if clamp is not None:
        out = [min(clamp, x) for x in out]
    return out


class ContextRopeTests(unittest.TestCase):
    def test_every_cut_of_nonlocally_tagged_tree(self):
        policy = PrefixMinPolicy()
        rng = random.Random(7301)
        for n in range(1, 90):
            xs = [rng.randrange(-50, 51) for _ in range(n)]
            original = Rope.from_values(policy, xs)
            for tag in [(1, None), (2, None), (1, -8), (3, None)]:
                transformed = original.apply(tag)
                expected = min_action(xs, tag)
                for k in range(n + 1):
                    left, right = transformed.split(k)
                    self.assertEqual(left.to_list(), expected[:k])
                    self.assertEqual(right.to_list(), expected[k:])
                    left.audit()
                    right.audit()
                self.assertEqual(original.to_list(), xs)

    def test_random_branching_affine_edits(self):
        policy = AffineSumPolicy()
        rng = random.Random(992003)
        versions = [(Rope.empty(policy), [])]
        for _ in range(3000):
            rope, xs = rng.choice(versions)
            op = rng.randrange(8)
            if op == 0:
                value = rng.randrange(-20, 21)
                rope, xs = rope.append(value), xs + [value]
            elif op == 1:
                value = rng.randrange(-20, 21)
                rope, xs = rope.prepend(value), [value] + xs
            elif op == 2 and xs:
                i = rng.randrange(len(xs))
                value = rng.randrange(-20, 21)
                rope, xs = rope.set(i, value), xs[:i] + [value] + xs[i + 1:]
            elif op == 3:
                i = rng.randrange(len(xs) + 1)
                j = rng.randrange(i, len(xs) + 1)
                a, b = rng.randrange(-2, 3), rng.randrange(-5, 6)
                rope = rope.apply_range(i, j, (a, b))
                xs = xs[:i] + [a * x + b for x in xs[i:j]] + xs[j:]
            elif op == 4:
                other, ys = rng.choice(versions)
                if len(xs) + len(ys) <= 300:
                    rope, xs = rope.concat(other), xs + ys
            elif op == 5:
                i = rng.randrange(len(xs) + 1)
                j = rng.randrange(i, len(xs) + 1)
                rope, xs = rope.slice(i, j), xs[i:j]
            elif op == 6:
                rope, xs = rope.reverse(), xs[::-1]
            else:
                tag = (rng.randrange(-2, 3), rng.randrange(-5, 6))
                rope, xs = rope.apply(tag), [tag[0] * x + tag[1] for x in xs]
            self.assertEqual(rope.to_list(), xs)
            self.assertEqual(rope.summary.total if xs else 0, sum(xs))
            rope.audit()
            versions.append((rope, xs))
            if len(versions) > 160:
                versions.pop(rng.randrange(len(versions) - 1))
        for rope, xs in versions:
            self.assertEqual(rope.to_list(), xs)

    def test_random_branching_context_actions(self):
        policy = PrefixMinPolicy()
        rng = random.Random(77031)
        seed = [8, 9, 4, 6, 7, -3, 5, 1]
        versions = [(Rope.from_values(policy, seed), seed)]
        for _ in range(2400):
            rope, xs = rng.choice(versions)
            op = rng.randrange(8)
            if op == 0:
                tag = (rng.randrange(4), rng.choice([None, -1, 4, 9]))
                rope, xs = rope.apply(tag), min_action(xs, tag)
            elif op == 1:
                i = rng.randrange(len(xs) + 1)
                j = rng.randrange(i, len(xs) + 1)
                tag = (rng.randrange(4), rng.choice([None, -2, 3, 8]))
                rope = rope.apply_range(i, j, tag)
                xs = xs[:i] + min_action(xs[i:j], tag) + xs[j:]
            elif op == 2 and xs:
                i, value = rng.randrange(len(xs)), rng.randrange(-8, 13)
                rope, xs = rope.set(i, value), xs[:i] + [value] + xs[i + 1:]
            elif op == 3:
                other, ys = rng.choice(versions)
                if len(xs) + len(ys) <= 250:
                    rope, xs = rope.concat(other), xs + ys
            elif op == 4:
                i = rng.randrange(len(xs) + 1)
                j = rng.randrange(i, len(xs) + 1)
                rope, xs = rope.slice(i, j), xs[i:j]
            elif op == 5:
                value = rng.randrange(-8, 13)
                rope, xs = rope.prepend(value), [value] + xs
            elif op == 6:
                rope, xs = rope.reverse(), xs[::-1]
            else:
                value = rng.randrange(-8, 13)
                rope, xs = rope.append(value), xs + [value]
            self.assertEqual(rope.to_list(), xs)
            rope.audit()
            if xs:
                i = rng.randrange(len(xs))
                self.assertEqual(rope.get(i), xs[i])
            versions.append((rope, xs))
            if len(versions) > 180:
                versions.pop(rng.randrange(len(versions) - 1))
        for rope, xs in versions:
            self.assertEqual(rope.to_list(), xs)

    def test_aliasing_and_normalized_action_cost(self):
        policy = PrefixMinPolicy()
        base = Rope.from_values(policy, [8, 3, 9, 5])
        huge = base
        for _ in range(20):
            huge = huge.concat(huge)
        self.assertEqual(len(huge), 4 << 20)
        self.assertEqual(huge.audit()["unique_nodes"], 27)
        stats = Stats()
        tagged = huge
        for i in range(1000):
            tagged = tagged.apply((1, 7 if i % 2 else None), stats)
        self.assertEqual(stats.new_nodes, 1000)
        self.assertEqual(stats.node_visits, 1000)
        self.assertEqual(stats.pushes, 0)
        self.assertEqual(tagged.get(0), 7)
        self.assertEqual(tagged.get(len(tagged) - 1), 3)
        self.assertEqual(huge.get(0), 8)
        self.assertEqual(base.to_list(), [8, 3, 9, 5])

    def test_end_operations_and_validation(self):
        policy = AffineSumPolicy()
        rope = Rope.empty(policy)
        for value in range(1000):
            rope = rope.append(value)
        rope = rope.apply((3, 2))
        for value in range(500):
            first, rope = rope.pop_left()
            self.assertEqual(first, 3 * value + 2)
        for value in range(999, 499, -1):
            rope, last = rope.pop_right()
            self.assertEqual(last, 3 * value + 2)
        self.assertEqual(len(rope), 0)
        with self.assertRaises(IndexError): rope.get(0)
        with self.assertRaises(IndexError): rope.pop_left()
        with self.assertRaises(IndexError): rope.split(1)
        with self.assertRaises(IndexError): rope.slice(1, 0)
        with self.assertRaises(ValueError):
            rope.concat(Rope.empty(AffineSumPolicy()))

    def test_reverse_of_nonlocal_action_before_splits(self):
        policy = PrefixMinPolicy()
        xs = [20, 15, 17, 12, 19, 3, 8, 6, 9]
        original = Rope.from_values(policy, xs)
        rope = original.apply((1, None)).reverse()
        expected = min_action(xs, (1, None))[::-1]
        self.assertEqual(rope.to_list(), expected)
        self.assertEqual(rope.reverse().to_list(), expected[::-1])
        for k in range(len(xs) + 1):
            a, b = rope.split(k)
            self.assertEqual(a.to_list(), expected[:k])
            self.assertEqual(b.to_list(), expected[k:])
            a.audit()
            b.audit()
        self.assertEqual(original.to_list(), xs)


if __name__ == "__main__":
    unittest.main(verbosity=2)
