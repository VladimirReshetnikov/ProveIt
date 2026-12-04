"""Independent list-oracle checks for the finite jet algebra.

Run: python3 -m unittest -v test_jet_actions.py
The oracle explicitly constructs inclusive prefix arrays.  It does not use
the policy's jet, restriction, composition, or reversal formulas.
"""

from __future__ import annotations

from math import comb
import random
import unittest

from jet_actions import JetActions, Summary, Tag


def norm(value: int, modulus: int | None) -> int:
    return value if modulus is None else value % modulus


def prefixes(xs: list[int], modulus: int | None) -> list[int]:
    result = []
    total = 0
    for x in xs:
        total = norm(total + x, modulus)
        result.append(total)
    return result


def oracle_apply(policy: JetActions, tag: Tag, xs: list[tuple[int, ...]]) -> list[tuple[int, ...]]:
    q = policy.q
    powers = []
    for b in range(q + 1):
        row = [[x[b] for x in xs]]
        for _ in range(q - b):
            row.append(prefixes(row[-1], policy.modulus))
        powers.append(row)
    result = []
    for i in range(len(xs)):
        value = []
        for a in range(q + 1):
            total = 0
            for b in range(a + 1):
                for k, coefficient in enumerate(tag.A[a][b]):
                    total += coefficient * powers[b][k][i]
            for t, coefficient in enumerate(tag.p[a]):
                total += coefficient * comb(i + t, t)
            value.append(norm(total, policy.modulus))
        result.append(tuple(value))
    return result


def oracle_summary(policy: JetActions, xs: list[tuple[int, ...]]) -> Summary:
    rows = []
    for a in range(policy.q + 1):
        current = [x[a] for x in xs]
        row = []
        for _ in range(policy.q - a + 1):
            current = prefixes(current, policy.modulus)
            row.append(current[-1] if current else 0)
        rows.append(tuple(row))
    return Summary(len(xs), tuple(rows))


def random_tag(policy: JetActions, rng: random.Random) -> Tag:
    q = policy.q
    A = [
        [[rng.randrange(-2, 3) for _ in range(a - b + 1)] for b in range(a + 1)]
        for a in range(q + 1)
    ]
    p = [[rng.randrange(-2, 3) for _ in range(a + 1)] for a in range(q + 1)]
    return policy.make_tag(A, p)


class JetAlgebraTests(unittest.TestCase):
    def test_random_algebra_against_explicit_lists(self) -> None:
        rng = random.Random(20261203)
        self.cases = 0
        # Composite moduli deliberately test that no inverses are assumed.
        for modulus in (None, 2, 12, 101):
            for q in range(5):
                policy = JetActions(q, modulus)
                for _ in range(45):
                    n = rng.randrange(13)
                    xs = [
                        tuple(norm(rng.randrange(-5, 6), modulus) for _ in range(q + 1))
                        for _ in range(n)
                    ]
                    cut = rng.randrange(n + 1)
                    left, right = xs[:cut], xs[cut:]
                    summary = oracle_summary(policy, xs)
                    ls, rs = oracle_summary(policy, left), oracle_summary(policy, right)
                    old, new = random_tag(policy, rng), random_tag(policy, rng)
                    ys = oracle_apply(policy, old, xs)
                    self.assertEqual(policy.combine(ls, rs), summary)
                    self.assertEqual(policy.apply_summary(old, summary), oracle_summary(policy, ys))
                    self.assertEqual(
                        oracle_apply(policy, policy.compose(new, old, n), xs),
                        oracle_apply(policy, new, ys),
                    )
                    lt, rt = policy.restrict(old, ls, rs)
                    self.assertEqual(oracle_apply(policy, lt, left) + oracle_apply(policy, rt, right), ys)
                    self.assertEqual(policy.reverse_summary(summary), oracle_summary(policy, xs[::-1]))
                    reversed_tag = policy.reverse_tag(old, summary)
                    self.assertEqual(oracle_apply(policy, reversed_tag, xs[::-1]), ys[::-1])
                    self.assertEqual(policy.reverse_summary(policy.reverse_summary(summary)), summary)
                    self.assertEqual(
                        policy.reverse_tag(reversed_tag, policy.reverse_summary(summary)), old
                    )
                    self.assertEqual(oracle_apply(policy, policy.identity_tag(), xs), xs)
                    for x in xs[:2]:
                        self.assertEqual(policy.apply_value(old, x), oracle_apply(policy, old, [x])[0])
                        self.assertEqual(policy.leaf_summary(x), oracle_summary(policy, [x]))
                    self.cases += 1
        self.assertEqual(self.cases, 900)

    def test_unbounded_repeated_composition_keeps_fixed_shape(self) -> None:
        policy = JetActions(3, 1009)
        rng = random.Random(17)
        xs = [(i, i * i, 2 * i - 1, 7 - i) for i in range(8)]
        xs = [tuple(x % 1009 for x in row) for row in xs]
        ys = xs
        tag = policy.identity_tag()
        for step in range(300):
            # Resets, sign changes, polynomial drifts, and scans occur in
            # histories much longer than either q or the sequence length.
            new = random_tag(policy, rng)
            if step % 7 == 0:
                new = policy.replace_with_scan(3, 0, order=3, scale=-2)
            tag = policy.compose(new, tag, len(xs))
            ys = oracle_apply(policy, new, ys)
        self.assertEqual(oracle_apply(policy, tag, xs), ys)
        self.assertEqual(sum(len(poly) for row in tag.A for poly in row), comb(policy.q + 3, 3))
        self.assertEqual(sum(map(len, tag.p)), comb(policy.q + 2, 2))

    def test_singular_reversal_uses_original_jets(self) -> None:
        policy = JetActions(2)
        xs = [(3, 4, 9), (1, -2, 8), (5, 7, -1), (-2, 0, 6)]
        tag = policy.replace_with_scan(2, 0, order=2)
        expected = oracle_apply(policy, tag, xs)[::-1]
        actual = oracle_apply(policy, policy.reverse_tag(tag, oracle_summary(policy, xs)), xs[::-1])
        self.assertEqual(actual, expected)

    def test_convenience_constructors(self) -> None:
        policy = JetActions(2)
        self.assertEqual(policy.element([1, 2, -3]), (1, 2, -3))
        self.assertEqual(JetActions(2, 12).element([-1, 12, 25]), (11, 0, 1))
        xs = [(2, 10, 0), (3, 20, 0), (-1, 30, 0)]
        self.assertEqual(
            oracle_apply(policy, policy.prefix_shear(1, 0, 2), xs),
            [(2, 14, 0), (3, 30, 0), (-1, 38, 0)],
        )
        self.assertEqual(
            oracle_apply(policy, policy.replace_with_scan(2, 0, 2), xs),
            [(2, 10, 2), (3, 20, 7), (-1, 30, 11)],
        )
        self.assertEqual(
            oracle_apply(policy, policy.polynomial_drift(2, [1, 2, 3]), xs),
            [(2, 10, 6), (3, 20, 14), (-1, 30, 25)],
        )
        tag = policy.pointwise([[0, 0, 0], [2, 1, 0], [0, -1, 3]], [4, 5, 6])
        self.assertEqual(oracle_apply(policy, tag, xs), [(4, 19, -4), (4, 31, -14), (4, 33, -24)])

    def test_invalid_operations_are_rejected(self) -> None:
        with self.assertRaises(ValueError):
            JetActions(-1)
        with self.assertRaises(ValueError):
            JetActions(1, 1)
        policy = JetActions(2)
        with self.assertRaises(ValueError):
            policy.prefix_shear(0, 0)
        with self.assertRaises(ValueError):
            policy.scan_shear(2, 1, order=2)
        with self.assertRaises(ValueError):
            policy.polynomial_drift(0, [0, 1])
        with self.assertRaises(ValueError):
            policy.pointwise([[1, 1, 0], [0, 1, 0], [0, 0, 1]])
        with self.assertRaises(ValueError):
            policy.leaf_summary((1, 2))
        with self.assertRaises(ValueError):
            policy.element([1, 2])
        with self.assertRaises(TypeError):
            policy.element([1, 2, 3.0])


if __name__ == "__main__":
    unittest.main(verbosity=2)
