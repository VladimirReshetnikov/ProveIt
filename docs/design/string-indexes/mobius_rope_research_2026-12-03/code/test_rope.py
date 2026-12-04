"""Branching, lazy-action, reversal and seam checks against flat exact oracles."""
import random
import unittest

from projective import PrimeField, QQ, encode, naive_lcp, transform, witness
from rope import MobiusRope


class PersistentRopeTests(unittest.TestCase):
    def assert_version(self, arena, version, flat):
        self.assertEqual(arena.values(version), tuple(flat))
        self.assertEqual(arena.code(version), encode(flat, arena.field))
        arena.check(version)

    def test_exhaustive_cuts_and_reverse(self):
        rng = random.Random(10527)
        arena = MobiusRope(PrimeField(7))
        for length in range(35):
            data = tuple(rng.choice([None, 0, 1, 2, 3, 4]) for _ in range(length))
            v = arena.make(data)
            self.assert_version(arena, arena.reverse(v), data[::-1])
            for cut in range(length + 1):
                before = arena.repair_candidates
                a, b = arena.split(v, cut)
                self.assertLessEqual(arena.repair_candidates - before, 6)
                self.assert_version(arena, a, data[:cut])
                self.assert_version(arena, b, data[cut:])
                before = arena.repair_candidates
                joined = arena.concat(a, b)
                self.assertLessEqual(arena.repair_candidates - before, 6)
                self.assert_version(arena, joined, data)

    def test_arbitrary_branching_history(self):
        rng = random.Random(716117)
        field = PrimeField(101)
        arena = MobiusRope(field)
        values = tuple(rng.choice([None, 0, 1, 2, 3, 4, 5]) for _ in range(30))
        versions = [(arena.make(values), values)]
        matrices = [(1, 3, 1, 5), (0, 1, 1, 0), (1, 1, 0, 1), (2, 0, 0, 1)]
        for operation in range(1600):
            v, data = rng.choice(versions)
            kind = rng.randrange(8)
            lo = rng.randrange(len(data) + 1)
            hi = rng.randrange(lo, len(data) + 1)
            if kind == 0 and data:
                index = rng.randrange(len(data))
                x = rng.choice([None, rng.randrange(field.p)])
                result = arena.set(v, index, x)
                expected = data[:index] + (x,) + data[index + 1:]
            elif kind == 1:
                matrix = rng.choice(matrices)
                result = arena.act_range(v, lo, hi, matrix)
                expected = data[:lo] + transform(data[lo:hi], matrix, field) + data[hi:]
            elif kind == 2:
                result = arena.reverse_range(v, lo, hi)
                expected = data[:lo] + data[lo:hi][::-1] + data[hi:]
            elif kind == 3:
                other, other_data = rng.choice(versions)
                i = rng.randrange(len(other_data) + 1)
                j = rng.randrange(i, len(other_data) + 1)
                result = arena.splice(v, lo, hi, arena.slice(other, i, j))
                expected = data[:lo] + other_data[i:j] + data[hi:]
            elif kind == 4:
                result = arena.slice(v, lo, hi)
                expected = data[lo:hi]
            elif kind == 5:
                result = arena.reverse(v)
                expected = data[::-1]
            elif kind == 6:
                matrix = rng.choice(matrices)
                result = arena.act(v, matrix)
                expected = transform(data, matrix, field)
                self.assertTrue(arena.equal(v, result))
                self.assertTrue(arena.fixed_map_equal(v, result, matrix))
            else:
                other, other_data = rng.choice(versions)
                if len(data) + len(other_data) > 180:
                    other, other_data = arena.slice(other, 0, 2), other_data[:2]
                result = arena.concat(v, other)
                expected = data + other_data
            versions.append((result, tuple(expected)))
            self.assert_version(arena, result, expected)
            old, old_data = rng.choice(versions)
            self.assertEqual(arena.values(old), old_data)
            if operation % 13 == 0:
                other, other_data = rng.choice(versions)
                self.assertEqual(arena.lcp(result, other), naive_lcp(expected, other_data, field))
                if len(expected) == len(other_data):
                    self.assertEqual(arena.equal(result, other),
                                     witness(expected, other_data, field) is not None)
        for old, old_data in versions[::17]:
            self.assertEqual(arena.values(old), old_data)

    def test_rational_poles_and_persistence(self):
        arena = MobiusRope(QQ)
        initial = (0, 1, None, 2, -1, 1, 0)
        a = arena.make(initial)
        b = arena.act(a, (0, 1, 1, 0))
        c = arena.act_range(b, 1, 6, (1, 2, 1, 1))
        expected_b = transform(initial, (0, 1, 1, 0), QQ)
        expected_c = expected_b[:1] + transform(expected_b[1:6], (1, 2, 1, 1), QQ) + expected_b[6:]
        self.assert_version(arena, a, initial)

        self.assert_version(arena, b, expected_b)
        self.assert_version(arena, c, expected_c)
        self.assertTrue(arena.equal(a, b))
        self.assertIsNotNone(arena.witness(a, b))
        for v in [a, b, c]:
            with self.assertRaises(ValueError):
                arena.act(v, (1, 2, 2, 4))
        self.assert_version(arena, a, initial)

    def test_caller_mutation_does_not_change_lazy_tag(self):
        arena = MobiusRope(QQ)
        a = arena.make([0, 1, 2, 3])
        matrix = [1, 1, 0, 1]
        b = arena.act(a, matrix)
        matrix[1] = 7
        self.assert_version(arena, b, [1, 2, 3, 4])
        self.assert_version(arena, a, [0, 1, 2, 3])

    def test_greedy_partition_against_dynamic_program(self):
        rng = random.Random(3719)
        arena = MobiusRope(PrimeField(7))
        for _ in range(100):
            n = rng.randrange(13)
            a = tuple(rng.randrange(5) for _ in range(n))
            b = tuple(rng.randrange(5) for _ in range(n))
            dp = [0] + [n + 1] * n
            for i in range(n):
                for j in range(i + 1, n + 1):
                    if witness(a[i:j], b[i:j], arena.field) is not None:
                        dp[j] = min(dp[j], dp[i] + 1)
            pieces = arena.pieces(arena.make(a), arena.make(b))
            self.assertEqual(len(pieces), dp[n])
            for lo, hi, matrix in pieces:
                self.assertEqual(transform(a[lo:hi], matrix, arena.field), b[lo:hi])

    def test_long_repeated_prefix_remote_repairs(self):
        arena = MobiusRope(PrimeField(101))
        a = arena.make([5, 6, 7])
        for length in [1, 8, 64, 1024, 16384]:
            data = (1,) * length + (2, 1) * length + (3,)
            b = arena.make(data)
            before = arena.repair_candidates
            joined = arena.concat(a, b)
            self.assertLessEqual(arena.repair_candidates - before, 6)
            self.assertEqual(arena.code(joined), encode((5, 6, 7) + data, arena.field))


if __name__ == "__main__":
    unittest.main(verbosity=2)
