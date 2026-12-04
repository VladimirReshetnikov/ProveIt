"""Independent semantic tests for positional catenable deques.

Run from the package root with:
    python3 -m unittest discover -s tests -v

The oracle is a plain Python list; it shares no implementation helpers with
``pcd``.  Tests deliberately retain and reuse old versions, including using the
same deque twice as the operands of a concatenation.
"""

from __future__ import annotations

import random
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from pcd import Algebra, Deque  # noqa: E402


def normalize(x: int, modulus: int | None) -> int:
    return x if modulus is None else x % modulus


def flat_action(xs: list[int], a: int, coeffs: tuple[int, ...],
                modulus: int | None) -> list[int]:
    return [
        normalize(a * x + sum(c * i ** j for j, c in enumerate(coeffs)), modulus)
        for i, x in enumerate(xs)
    ]


def flat_moments(xs: list[int], moment_degree: int,
                 modulus: int | None) -> tuple[int, ...]:
    return tuple(
        normalize(sum(i ** j * x for i, x in enumerate(xs)), modulus)
        for j in range(moment_degree + 1)
    )


class PositionalCatenableDequeTests(unittest.TestCase):
    def check(self, q: Deque, xs: list[int], moment_degree: int = 2,
              modulus: int | None = None) -> None:
        """Observe a retained version without editing the oracle."""
        expected = [normalize(x, modulus) for x in xs]
        self.assertEqual(len(q), len(expected))
        self.assertEqual(q.to_list(), expected)
        self.assertEqual(q.moments(), flat_moments(expected, moment_degree, modulus))
        if expected:
            self.assertEqual(q.peek_front(), expected[0])
            self.assertEqual(q.peek_back(), expected[-1])

    def test_empty_and_singleton(self) -> None:
        alg = Algebra(degree=2, moment_degree=2, modulus=None)
        q = Deque.empty(alg)
        self.check(q, [])
        self.check(q.reverse(), [])
        self.check(q.apply(0, (17, -4, 3)), [])
        for name in ("pop_front", "pop_back", "peek_front", "peek_back"):
            with self.subTest(operation=name):
                with self.assertRaises(IndexError):
                    getattr(q, name)()
        for x in (-13, 0, 29):
            for r in (q.push_front(x), q.push_back(x)):
                self.check(r, [x])
                for pop in (r.pop_front, r.pop_back):
                    got, rest = pop()
                    self.assertEqual(got, x)
                    self.check(rest, [])
                self.check(r, [x])
        self.check(q, [])

    def test_construction_at_buffer_boundaries(self) -> None:
        alg = Algebra(degree=2, moment_degree=2, modulus=None)
        sizes = list(range(34)) + [47, 63, 64, 65, 127, 128, 129, 255, 256,
                                    257, 511, 512, 513, 1024]
        for n in sizes:
            with self.subTest(n=n):
                xs = [i * i - 7 * i + 3 for i in range(n)]
                self.check(Deque.from_iterable(iter(xs), alg), xs)

    def test_concatenation_boundary_matrix(self) -> None:
        alg = Algebra(degree=2, moment_degree=2, modulus=None)
        sizes = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 31, 32, 63]
        values = {n: [11 * i - n for i in range(n)] for n in sizes}
        deques = {n: Deque.from_iterable(values[n], alg) for n in sizes}
        for n in sizes:
            for m in sizes:
                with self.subTest(left=n, right=m):
                    q, r = deques[n], deques[m]
                    joined = q.concat(r)
                    self.check(joined, values[n] + values[m])
                    self.check(q, values[n])
                    self.check(r, values[m])

    def test_drain_from_both_ends_and_reuse_snapshots(self) -> None:
        alg = Algebra(degree=2, moment_degree=2, modulus=None)
        for n in [1, 2, 3, 4, 5, 6, 7, 15, 31, 32, 33, 127, 512]:
            initial = [5 * i - 17 for i in range(n)]
            original = Deque.from_iterable(initial, alg)
            for mode in ("front", "back", "alternate"):
                q, xs = original, initial.copy()
                retained = []
                for step in range(n):
                    if step % 17 == 0:
                        retained.append((q, xs.copy()))
                    front = mode == "front" or (mode == "alternate" and step % 2 == 0)
                    if front:
                        value, q = q.pop_front()
                        expected = xs.pop(0)
                    else:
                        value, q = q.pop_back()
                        expected = xs.pop()
                    self.assertEqual(value, expected, (n, mode, step))
                    self.assertEqual(len(q), len(xs))
                    self.assertEqual(q.moments(), flat_moments(xs, 2, None))
                self.check(q, [])
                for saved, expected in retained:
                    self.check(saved, expected)
                self.check(original, initial)

    def test_polynomial_actions_and_zero_multiplier(self) -> None:
        alg = Algebra(degree=3, moment_degree=4, modulus=None)
        xs = [i * i - 5 for i in range(61)]
        q = Deque.from_iterable(xs, alg)
        operations = [
            (1, (0, 0, 0, 0)),
            (0, (7, 0, 0, 0)),
            (0, (-4, 3, -2, 1)),
            (-2, (3, 0, -1, 2)),
            (3, (4, -2, 0, 0)),
        ]
        for a, coeffs in operations:
            with self.subTest(a=a, coeffs=coeffs):
                self.check(q.apply(a, coeffs), flat_action(xs, a, coeffs, None), 4)
                self.check(q, xs, 4)
        r, expected = q, xs
        for a, coeffs in operations:
            r = r.apply(a, coeffs)
            expected = flat_action(expected, a, coeffs, None)
        self.check(r, expected, 4)

    def test_small_characteristic_modular_arithmetic(self) -> None:
        for modulus in (2, 3, 5, 7, 97):
            with self.subTest(modulus=modulus):
                alg = Algebra(degree=4, moment_degree=4, modulus=modulus)
                xs = [normalize(17 * i - 23, modulus) for i in range(137)]
                original = Deque.from_iterable(xs, alg)
                q = original
                for turn in range(20):
                    coeffs = tuple((turn + 2) * (j + 3) - 11 for j in range(5))
                    a = (turn % 5) - 2
                    q = q.apply(a, coeffs).reverse()
                    xs = flat_action(xs, a, coeffs, modulus)[::-1]
                    if turn % 3 == 0:
                        q = q.push_front(-7).push_back(19)
                        xs = [normalize(-7, modulus)] + xs + [normalize(19, modulus)]
                    if turn % 4 == 0:
                        first, q = q.pop_front()
                        self.assertEqual(first, xs.pop(0))
                        last, q = q.pop_back()
                        self.assertEqual(last, xs.pop())
                    self.check(q, xs, 4, modulus)
                self.check(original, [17 * i - 23 for i in range(137)], 4, modulus)

    def test_alternating_reversal_and_ramp(self) -> None:
        alg = Algebra(degree=2, moment_degree=3, modulus=1009)
        xs = [i - 19 for i in range(83)]
        xs = [x % 1009 for x in xs]
        q = Deque.from_iterable(xs, alg)
        versions = []
        for step in range(180):
            if step % 13 == 0:
                versions.append((q, xs.copy()))
            q = q.reverse().apply(-1, (step - 7, 3, -2))
            xs = flat_action(xs[::-1], -1, (step - 7, 3, -2), 1009)
            if step % 2 == 0:
                value, q = q.pop_front()
                self.assertEqual(value, xs.pop(0))
                q = q.push_back(step)
                xs.append(step % 1009)
            else:
                value, q = q.pop_back()
                self.assertEqual(value, xs.pop())
                q = q.push_front(-step)
                xs.insert(0, (-step) % 1009)
            self.check(q, xs, 3, 1009)
        for old, expected in versions:
            self.check(old, expected, 3, 1009)

    def test_positions_are_relative_at_action_time(self) -> None:
        alg = Algebra(degree=2, moment_degree=2, modulus=None)
        base = Deque.from_iterable([10, 20, 30, 40], alg)
        first = base.apply(1, (0, 1, 0))
        # Prepending does not retroactively re-evaluate an earlier ramp.
        second = first.push_front(99)
        self.check(first, [10, 21, 32, 43])
        self.check(second, [99, 10, 21, 32, 43])
        third = second.apply(1, (0, 1, 0))
        self.check(third, [99, 11, 23, 35, 47])
        value, fourth = third.pop_front()
        self.assertEqual(value, 99)
        self.check(fourth.apply(1, (0, 1, 0)), [11, 24, 37, 50])
        self.check(base, [10, 20, 30, 40])

    def test_independently_tagged_operands_and_nested_concatenation(self) -> None:
        alg = Algebra(degree=2, moment_degree=2, modulus=101)
        xs = [i - 7 for i in range(55)]
        ys = [3 * i + 1 for i in range(34)]
        q = Deque.from_iterable(xs, alg).apply(2, (5, -3, 1)).reverse()
        r = Deque.from_iterable(ys, alg).reverse().apply(-1, (0, 2, 2))
        qxs = flat_action(xs, 2, (5, -3, 1), 101)[::-1]
        rys = flat_action(ys[::-1], -1, (0, 2, 2), 101)
        combined = q.concat(r).concat(q.reverse()).apply(3, (1, 2, -1)).reverse()
        expected = flat_action(qxs + rys + qxs[::-1], 3, (1, 2, -1), 101)[::-1]
        self.check(combined, expected, 2, 101)
        self.check(q, qxs, 2, 101)
        self.check(r, rys, 2, 101)
        for i in range(len(expected)):
            if i % 2:
                got, combined = combined.pop_back()
                self.assertEqual(got, expected.pop())
            else:
                got, combined = combined.pop_front()
                self.assertEqual(got, expected.pop(0))
        self.check(combined, [], 2, 101)

    def test_self_concatenation_and_distinct_views_of_shared_parent(self) -> None:
        alg = Algebra(degree=2, moment_degree=2, modulus=257)
        q = Deque.from_iterable([2, 5, 9], alg)
        xs = [2, 5, 9]
        ancestors = []
        for stage in range(8):
            ancestors.append((q, xs.copy()))
            left = q.apply(stage % 3, (stage, -1, 1))
            right = q.reverse().apply(-2, (3, 2, 0))
            q = left.concat(right)
            xs = (flat_action(xs, stage % 3, (stage, -1, 1), 257)
                  + flat_action(xs[::-1], -2, (3, 2, 0), 257))
            self.check(q, xs, 2, 257)
        doubled = q.concat(q)
        self.check(doubled, xs + xs, 2, 257)
        self.check(q, xs, 2, 257)
        for old, expected in ancestors:
            self.check(old, expected, 2, 257)

    def test_repeated_transformed_pops_of_same_parent(self) -> None:
        alg = Algebra(degree=2, moment_degree=2, modulus=509)
        xs = [i * i - 19 * i for i in range(257)]
        parent = Deque.from_iterable(xs, alg)
        # Force structural work through many views of precisely the same object.
        for branch in range(80):
            a = branch % 4 - 1
            coeffs = (branch, 3 - branch, 2)
            q = parent.apply(a, coeffs)
            oracle = flat_action(xs, a, coeffs, 509)
            if branch % 2:
                q, oracle = q.reverse(), oracle[::-1]
            for step in range(19):
                if (step + branch) % 2:
                    value, q = q.pop_front()
                    self.assertEqual(value, oracle.pop(0))
                else:
                    value, q = q.pop_back()
                    self.assertEqual(value, oracle.pop())
            self.check(q, oracle, 2, 509)
        self.check(parent, xs, 2, 509)

    def test_degree_zero_and_zero_moment_degree(self) -> None:
        alg = Algebra(degree=0, moment_degree=0, modulus=None)
        xs = list(range(-20, 21))
        q = Deque.from_iterable(xs, alg)
        q = q.apply(0, (9,)).reverse().concat(q).apply(-3, (7,))
        expected = flat_action([9] * len(xs) + xs, -3, (7,), None)
        self.check(q, expected, 0)

    def test_cold_suspensions_before_first_traversal(self) -> None:
        """Build a mixed history without to_list/peeks warming its thunks."""
        alg = Algebra(degree=2, moment_degree=2, modulus=1031)
        q, xs = Deque.empty(alg), []
        retained = []
        for stage in range(90):
            block_xs = [normalize(stage * 7 - i * i, 1031)
                        for i in range(4 + stage % 9)]
            block = Deque.from_iterable(block_xs, alg)
            if stage % 2:
                q, xs = block.concat(q), block_xs + xs
            else:
                q, xs = q.concat(block), xs + block_xs
            if stage % 3 == 0:
                q = q.apply(-2, (stage, -3, 1)).reverse()
                xs = flat_action(xs, -2, (stage, -3, 1), 1031)[::-1]
            if stage % 11 == 0:
                retained.append((q, xs.copy()))
        # Querying cached moments should also preserve deferred structural work.
        self.assertEqual(q.moments(), flat_moments(xs, 2, 1031))
        expected = xs.copy()
        for step in range(len(expected)):
            if step % 3 == 0:
                value, q = q.pop_back()
                self.assertEqual(value, xs.pop())
            else:
                value, q = q.pop_front()
                self.assertEqual(value, xs.pop(0))
        self.check(q, [], 2, 1031)
        for old, old_xs in retained:
            self.check(old, old_xs, 2, 1031)

    def test_random_branching_and_confluent_histories(self) -> None:
        """Four seeded histories: 2,400 operations, all old versions retained."""
        for seed, modulus in [(173, None), (809, 2), (1201, 3), (4217, 1009)]:
            with self.subTest(seed=seed, modulus=modulus):
                rng = random.Random(seed)
                alg = Algebra(degree=2, moment_degree=3, modulus=modulus)
                snapshots = [(Deque.empty(alg), [])]
                # Include a substantial cold structure, so shared thunk forcing
                # is tested even when most random branches remain short.
                initial = [normalize(rng.randrange(-20, 21), modulus) for _ in range(181)]
                snapshots.append((Deque.from_iterable(initial, alg), initial))
                for step in range(600):
                    parent_index = (len(snapshots) - 1 if rng.random() < .45
                                    else rng.randrange(len(snapshots)))
                    parent, original = snapshots[parent_index]
                    xs = original.copy()
                    operation = rng.randrange(9)
                    if len(xs) >= 2000 and operation in (0, 1):
                        operation = 2
                    if operation in (0, 1):
                        value = rng.randrange(-50, 51)
                        if operation == 0:
                            q = parent.push_front(value)
                            xs.insert(0, normalize(value, modulus))
                        else:
                            q = parent.push_back(value)
                            xs.append(normalize(value, modulus))
                    elif operation in (2, 3) and xs:
                        if operation == 2:
                            value, q = parent.pop_front()
                            self.assertEqual(value, xs.pop(0))
                        else:
                            value, q = parent.pop_back()
                            self.assertEqual(value, xs.pop())
                    elif operation == 4:
                        q, xs = parent.reverse(), xs[::-1]
                    elif operation in (5, 6):
                        a = rng.randrange(-2, 3)
                        coeffs = tuple(rng.randrange(-3, 4) for _ in range(3))
                        q = parent.apply(a, coeffs)
                        xs = flat_action(xs, a, coeffs, modulus)
                    elif operation in (7, 8):
                        partner_index = (parent_index if operation == 8
                                         else rng.randrange(len(snapshots)))
                        partner, ys = snapshots[partner_index]
                        if len(xs) + len(ys) <= 2000:
                            q, xs = parent.concat(partner), xs + ys
                        else:
                            q, xs = parent.reverse(), xs[::-1]
                    else:
                        q = parent.push_back(0)
                        xs.append(0)
                    # Every operation is checked through exact cached moments
                    # and endpoints. Full traversals are sampled so the test
                    # does not repeatedly drain every retained large version,
                    # and so more suspensions remain cold between edits.
                    for observed, expected in ((q, xs), (parent, original)):
                        self.assertEqual(len(observed), len(expected))
                        self.assertEqual(observed.moments(),
                                         flat_moments(expected, 3, modulus))
                        if expected:
                            self.assertEqual(observed.peek_front(), expected[0])
                            self.assertEqual(observed.peek_back(), expected[-1])
                    if step % 17 == 0:
                        self.check(q, xs, 3, modulus)
                        self.check(parent, original, 3, modulus)
                    snapshots.append((q, xs))
                    if step % 41 == 0:
                        for _ in range(3):
                            saved, expected = rng.choice(snapshots)
                            self.check(saved, expected, 3, modulus)
                for saved, expected in snapshots[::37]:
                    self.check(saved, expected, 3, modulus)


if __name__ == "__main__":
    unittest.main(verbosity=2)
