"""Independent dense-oracle validation for AffineMerge.

Run from the package directory with:
    python3 -m unittest discover -s tests -v

The oracle uses ordinary Python lists and direct scalar three-way semantics. It
does not use the implementation's affine-root or exception-mask algorithms.
"""

from __future__ import annotations

import itertools
from fractions import Fraction
from pathlib import Path
import random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from affinemerge import Arena  # noqa: E402


def dense_merge(base, left, right):
    """Independent point-by-point definition, with explicit conflict indexes."""
    output = []
    conflicts = []
    for index, (before, ours, theirs) in enumerate(zip(base, left, right)):
        if ours != before and theirs != before and ours != theirs:
            conflicts.append(index)
        output.append(theirs if ours == before else ours)
    return output, conflicts


def dense_affine(values, low, high, scale, offset):
    answer = list(values)
    for index in range(low, high):
        answer[index] = scale * answer[index] + offset
    return answer


def dense_guarded(values, low, high, sentinel, scale, offset, replacement=None):
    answer = list(values)
    protected = sentinel if replacement is None else replacement
    for index in range(low, high):
        before = answer[index]
        answer[index] = protected if before == sentinel else scale * before + offset
    return answer


class AffineMergeValidation(unittest.TestCase):
    def assert_version(self, version, expected, anchor):
        """Check public values, every leaf meaning, coverage and AVL invariants."""
        self.assertEqual(list(version.materialize()), list(expected))
        version.validate()
        for index, value in enumerate(expected):
            self.assertEqual(version.get(index), value, (index, expected))
        position = 0
        for low, high, function in version.segments():
            self.assertEqual(low, position)
            self.assertGreater(high, low)
            self.assertEqual(tuple(function.template.keys),
                             tuple(sorted(set(function.template.keys))))
            self.assertEqual(len(function.template.keys),
                             len(function.template.values))
            for index in range(low, high):
                self.assertEqual(function.evaluate(anchor[index]), expected[index])
            position = high
        self.assertEqual(position, len(expected))

    def assert_mask(self, mask, expected_positions, length):
        positions = list(expected_positions)
        expected_set = set(positions)
        self.assertEqual(mask.total, len(positions))
        self.assertEqual(list(mask.report()), positions)
        for index in range(length):
            self.assertEqual(mask.contains(index), index in expected_set)
        rank = 0
        self.assertEqual(mask.rank(0), 0)
        for stop in range(1, length + 1):
            rank += int(stop - 1 in expected_set)
            self.assertEqual(mask.rank(stop), rank)
        for order, index in enumerate(positions):
            self.assertEqual(mask.select(order), index)
        position = 0
        count_sum = 0
        for piece in mask.pieces:
            self.assertEqual(piece.start, position)
            self.assertGreater(piece.end, piece.start)
            self.assertEqual(tuple(piece.keys), tuple(sorted(set(piece.keys))))
            actual = sum(piece.start <= index < piece.end for index in positions)
            self.assertEqual(piece.count, actual)
            count_sum += piece.count
            position = piece.end
        self.assertEqual(position, length)
        self.assertEqual(count_sum, len(positions))

    def test_affine_composition_negative_zero_and_retained_versions(self):
        anchor = [Fraction(-3, 2), 0, 1, Fraction(5, 3), 7]
        arena = Arena(anchor)
        base = arena.initial
        first = base.affine(0, 5, 2, 3)
        second = first.affine(1, 4, -3, Fraction(1, 2))
        zeroed = second.affine(2, 5, 0, Fraction(11, 7))
        empty = second.affine(3, 3, 700, -999)
        assigned = zeroed.assign(0, Fraction(-9, 5))
        self.assert_version(base, anchor, anchor)
        first_values = dense_affine(anchor, 0, 5, 2, 3)
        second_values = dense_affine(first_values, 1, 4, -3, Fraction(1, 2))
        zeroed_values = dense_affine(second_values, 2, 5, 0, Fraction(11, 7))
        assigned_values = list(zeroed_values)
        assigned_values[0] = Fraction(-9, 5)
        self.assert_version(first, first_values, anchor)
        self.assert_version(second, second_values, anchor)
        self.assert_version(empty, second_values, anchor)
        self.assert_version(zeroed, zeroed_values, anchor)
        self.assert_version(assigned, assigned_values, anchor)
        self.assert_version(second.branch(), second_values, anchor)

    def test_one_merge_root_and_three_conflict_roots(self):
        anchor = [0, 1, Fraction(1, 2), 2, -1, 3, 0, Fraction(1, 2)]
        arena = Arena(anchor)
        base = arena.initial
        left = base.affine(0, len(anchor), 2, 0)
        right = base.affine(0, len(anchor), 0, 1)
        merged = arena.merge(base, left, right)
        expected, conflicts = dense_merge(anchor, [2*x for x in anchor],
                                          [1] * len(anchor))
        self.assert_version(merged.version, expected, anchor)
        self.assert_mask(merged.conflicts, conflicts, len(anchor))
        self.assertEqual(len(list(merged.version.segments())), 1)
        self.assertLessEqual(len(list(merged.version.segments())[0][2].template.keys), 1)
        self.assertEqual(len(merged.conflicts.pieces), 1)
        self.assertLessEqual(len(merged.conflicts.pieces[0].keys), 3)
        # 0, 1, and 1/2 witness the three distinct no-conflict equalities.
        self.assertFalse(merged.conflicts.contains(0))
        self.assertFalse(merged.conflicts.contains(1))
        self.assertFalse(merged.conflicts.contains(2))
        self.assertTrue(merged.conflicts.contains(3))

    def test_identical_default_lines_with_exception_only_conflict(self):
        anchor = [0, 1, 2, 0, Fraction(1, 2), -2]
        arena = Arena(anchor)
        original = arena.initial
        twice = original.affine(0, len(anchor), 2, 0)
        one = original.affine(0, len(anchor), 0, 1)
        exceptional = arena.merge(original, twice, one).version
        other = original.affine(0, len(anchor), 3, 2)
        # The merge base is 2*A, not the immutable anchor. The default of the
        # left input equals that base; its exceptions alone create conflicts.
        merged = arena.merge(twice, exceptional, other)
        before = [2*x for x in anchor]
        ours = [1 if x == 0 else 2*x for x in anchor]
        theirs = [3*x+2 for x in anchor]
        expected, conflicts = dense_merge(before, ours, theirs)
        self.assert_version(merged.version, expected, anchor)
        self.assert_mask(merged.conflicts, conflicts, len(anchor))
        self.assertEqual(conflicts, [0, 3])
        self.assertFalse(merged.conflicts.pieces[0].default)

    def test_all_identical_pair_shortcuts(self):
        anchor = [0, 1, 2, 5, -2]
        arena = Arena(anchor)
        a = arena.initial
        b = a.affine(0, len(anchor), -2, 7)
        b_values = [-2*x+7 for x in anchor]
        cases = [(a, a, b, b_values), (a, b, a, b_values),
                 (a, b, b, b_values), (b, b, b, b_values)]
        for base, left, right, expected in cases:
            with self.subTest(base=list(base.materialize()),
                              left=list(left.materialize()),
                              right=list(right.materialize())):
                answer = arena.merge(base, left, right)
                self.assert_version(answer.version, expected, anchor)
                self.assert_mask(answer.conflicts, [], len(anchor))

    def test_all_constant_lines_and_rootless_equations(self):
        anchor = [Fraction(-1, 3), 0, 1, 2, 5]
        arena = Arena(anchor)
        b = arena.initial.affine(0, len(anchor), 0, 0)
        l = arena.initial.affine(0, len(anchor), 0, 1)
        r = arena.initial.affine(0, len(anchor), 0, 2)
        answer = arena.merge(b, l, r)
        self.assert_version(answer.version, [1]*len(anchor), anchor)
        self.assert_mask(answer.conflicts, range(len(anchor)), len(anchor))
        self.assertEqual(answer.conflicts.pieces[0].keys, ())

    def test_repeated_merges_frames_and_same_position_copy(self):
        anchor = [0, 1, 2, Fraction(1, 2), 3, 0, 1, 2, -1, 4]
        arena = Arena(anchor)
        base = arena.initial
        n = len(anchor)
        m1 = arena.merge(base, base.affine(0, n, 2, 0),
                         base.affine(0, n, 0, 1)).version
        v1 = [1 if x == 0 else 2*x for x in anchor]
        left = m1.affine(1, 9, -2, Fraction(3, 2))
        lv = dense_affine(v1, 1, 9, -2, Fraction(3, 2))
        right = m1.affine(0, 6, Fraction(2, 3), -1).assign(7, -9)
        rv = dense_affine(v1, 0, 6, Fraction(2, 3), -1)
        rv[7] = -9
        m2 = arena.merge(m1, left, right)
        v2, conflicts = dense_merge(v1, lv, rv)
        self.assert_version(m2.version, v2, anchor)
        self.assert_mask(m2.conflicts, conflicts, n)
        copied = base.copy_range(m2.version, 2, 8)
        cv = list(anchor)
        cv[2:8] = v2[2:8]
        self.assert_version(copied, cv, anchor)
        self.assert_version(m1, v1, anchor)
        self.assert_version(base, anchor, anchor)
        self.assert_version(copied.copy_range(left, 4, 4), cv, anchor)
        self.assert_version(base.copy_range(m2.version, 0, n), v2, anchor)

    def test_split_one_exception_template_and_tag_only_one_fragment(self):
        anchor = [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2]
        arena = Arena(anchor)
        n = len(anchor)
        base = arena.initial
        merged = arena.merge(base, base.affine(0, n, 2, 0),
                              base.affine(0, n, 0, 1)).version
        mv = [1 if x == 0 else 2*x for x in anchor]
        first = merged.affine(3, 9, -3, 7)
        second = merged.affine(1, 11, 0, -5)
        third = first.copy_range(second, 5, 10)
        fv = dense_affine(mv, 3, 9, -3, 7)
        sv = dense_affine(mv, 1, 11, 0, -5)
        tv = list(fv)
        tv[5:10] = sv[5:10]
        self.assert_version(merged, mv, anchor)
        self.assert_version(first, fv, anchor)
        self.assert_version(second, sv, anchor)
        self.assert_version(third, tv, anchor)

    def test_exhaustive_small_affine_triples(self):
        anchor = [-3, -2, -1, Fraction(-1, 2), 0,
                  Fraction(1, 2), 1, 2, 3]
        arena = Arena(anchor)
        n = len(anchor)
        coefficients = list(itertools.product((-1, 0, 1), repeat=2))
        versions = [arena.initial.affine(0, n, a, b) for a, b in coefficients]
        dense = [[a*x+b for x in anchor] for a, b in coefficients]
        for bi, li, ri in itertools.product(range(len(versions)), repeat=3):
            answer = arena.merge(versions[bi], versions[li], versions[ri])
            expected, conflicts = dense_merge(dense[bi], dense[li], dense[ri])
            self.assert_version(answer.version, expected, anchor)
            self.assert_mask(answer.conflicts, conflicts, n)
            self.assertLessEqual(len(list(answer.version.segments())[0][2].template.keys), 1)
            self.assertLessEqual(len(answer.conflicts.pieces[0].keys), 3)

    def test_1600_branching_operations_against_independent_lists(self):
        rng = random.Random(0xAF11_3E26)
        anchor = [Fraction(rng.randrange(-3, 5), rng.choice((1, 1, 2, 3)))
                  for _ in range(25)]
        arena = Arena(anchor)
        versions = [arena.initial]
        oracles = [tuple(anchor)]
        scales = [-2, -1, 0, Fraction(1, 2), 1, 2, Fraction(3, 2)]
        offsets = [-3, -1, 0, 1, 3, Fraction(1, 3)]
        n = len(anchor)
        merges = 0
        for step in range(1600):
            parent = rng.randrange(len(versions))
            old = versions[parent]
            before = list(oracles[parent])
            operation = rng.randrange(20)
            low, high = sorted((rng.randrange(n+1), rng.randrange(n+1)))
            if operation < 8:
                scale = rng.choice(scales)
                offset = rng.choice(offsets)
                result = old.affine(low, high, scale, offset)
                expected = dense_affine(before, low, high, scale, offset)
            elif operation < 12:
                index = rng.randrange(n)
                value = Fraction(rng.randrange(-11, 12), rng.randrange(1, 5))
                result = old.assign(index, value)
                expected = list(before)
                expected[index] = value
            elif operation < 15:
                source = rng.randrange(len(versions))
                result = old.copy_range(versions[source], low, high)
                expected = list(before)
                expected[low:high] = oracles[source][low:high]
            elif operation < 19:
                left = rng.randrange(len(versions))
                right = rng.randrange(len(versions))
                merged = arena.merge(old, versions[left], versions[right])
                result = merged.version
                expected, conflicts = dense_merge(before, oracles[left], oracles[right])
                self.assert_mask(merged.conflicts, conflicts, n)
                merges += 1
            else:
                result = old.branch()
                expected = list(before)
            with self.subTest(step=step, operation=operation, parent=parent):
                self.assert_version(result, expected, anchor)
                self.assert_version(old, before, anchor)
                historical = rng.randrange(len(versions))
                self.assert_version(versions[historical], oracles[historical], anchor)
            versions.append(result)
            oracles.append(tuple(expected))
        self.assertGreaterEqual(merges, 250)
        for version, expected in zip(versions, oracles):
            self.assert_version(version, expected, anchor)

    def test_dense_conflicts_stay_one_constant_mask(self):
        n = 8192
        anchor = [index % 17 for index in range(n)]
        arena = Arena(anchor)
        base = arena.initial
        left = base.affine(0, n, 1, 1)
        right = base.affine(0, n, 1, 2)
        answer = arena.merge(base, left, right)
        self.assertEqual(answer.conflicts.total, n)
        self.assertEqual(len(answer.conflicts.pieces), 1)
        self.assertEqual(answer.conflicts.pieces[0].keys, ())
        self.assertTrue(answer.conflicts.pieces[0].default)
        self.assertEqual(len(list(answer.version.segments())), 1)
        for index in (0, 1, 1024, 4096, n-1):
            self.assertEqual(answer.version.get(index), anchor[index]+1)
            self.assertEqual(answer.conflicts.select(index), index)
            self.assertEqual(answer.conflicts.rank(index), index)
        answer.version.validate()

    def test_many_changes_few_conflicts_exact_count_and_order(self):
        n = 10003
        anchor = [index % 2 for index in range(n)]
        positions = [7, 101, 1024, 8001, n-1]
        for index in positions:
            anchor[index] = 2
        arena = Arena(anchor)
        base = arena.initial
        answer = arena.merge(base, base.affine(0, n, 2, 0),
                              base.affine(0, n, 0, 1))
        self.assertEqual(answer.conflicts.total, len(positions))
        self.assertEqual(list(answer.conflicts.report()), positions)
        for order, index in enumerate(positions):
            self.assertEqual(answer.conflicts.select(order), index)
        for stop in (0, 7, 8, 101, 102, 1024, 1025, 8001, 8002, n):
            self.assertEqual(answer.conflicts.rank(stop),
                             sum(index < stop for index in positions))
        self.assertLessEqual(len(answer.conflicts.pieces[0].keys), 3)
        self.assertLessEqual(len(list(answer.version.segments())[0][2].template.keys), 1)
        self.assertEqual(answer.version.get(7), 4)
        self.assertEqual(answer.version.get(0), 1)
        self.assertEqual(answer.version.get(1), 2)
        answer.version.validate()

    def test_nonempty_anchor_contract_and_empty_range_operations(self):
        with self.assertRaises(ValueError):
            Arena([])
        arena = Arena([Fraction(2, 3)])
        initial = arena.initial
        changed = initial.affine(0, 0, -2, 7)
        copied = changed.copy_range(initial, 0, 0)
        answer = arena.merge(initial, changed, copied)
        self.assert_version(initial, [Fraction(2, 3)], [Fraction(2, 3)])
        self.assert_version(changed, [Fraction(2, 3)], [Fraction(2, 3)])
        self.assert_version(answer.version, [Fraction(2, 3)], [Fraction(2, 3)])
        self.assert_mask(answer.conflicts, [], 1)

    def test_guarded_transform_existing_exceptions_override_default_root(self):
        anchor = [0, 1, 2, Fraction(1, 2), -1, 0, 2]
        arena = Arena(anchor)
        base = arena.initial
        n = len(anchor)
        merged = arena.merge(base, base.affine(0, n, 2, 0),
                              base.affine(0, n, 0, 1)).version
        before = [1 if x == 0 else 2*x for x in anchor]
        # The default function has value 0 at x=0, but the actual exception
        # there has value 1. A sentinel test must inspect the actual function.
        absent_sentinel = merged.guarded_affine(0, n, 0, -3, Fraction(2, 5), 99)
        absent_expected = dense_guarded(before, 0, n, 0, -3, Fraction(2, 5), 99)
        self.assert_version(absent_sentinel, absent_expected, anchor)
        # Sentinel 1 occurs both at exception key 0 and default root 1/2.
        both_sources = merged.guarded_affine(0, n, 1, Fraction(-2, 3), 7,
                                              Fraction(9, 4))
        both_expected = dense_guarded(before, 0, n, 1, Fraction(-2, 3), 7,
                                      Fraction(9, 4))
        self.assert_version(both_sources, both_expected, anchor)
        preserve = merged.guarded_affine(1, 6, 1, -2, -1)
        self.assert_version(preserve, dense_guarded(before, 1, 6, 1, -2, -1), anchor)
        self.assert_version(merged, before, anchor)

    def test_guarded_zero_slope_and_constant_default_with_exceptions(self):
        anchor = [0, 1, 2, Fraction(1, 2), 1, -2]
        arena = Arena(anchor)
        base = arena.initial
        n = len(anchor)
        # Merging chooses constant 1 except at anchor value 1, where it adopts 2.
        exceptional_constant = arena.merge(base, base.affine(0, n, 0, 1),
                                            base.affine(0, n, 2, 0)).version
        before = [2 if x == 1 else 1 for x in anchor]
        constant_guard = exceptional_constant.guarded_affine(0, n, 1, -4, 3,
                                                              Fraction(5, 7))
        self.assert_version(constant_guard,
                            dense_guarded(before, 0, n, 1, -4, 3, Fraction(5, 7)),
                            anchor)
        # A zero affine scale must not discard the separately protected sentinel.
        zero_guard = base.guarded_affine(0, n, 0, 0, 7)
        self.assert_version(zero_guard, dense_guarded(anchor, 0, n, 0, 0, 7), anchor)
        zero_replaced = zero_guard.guarded_affine(1, 5, 7, 0, -9, Fraction(1, 11))
        self.assert_version(zero_replaced,
                            dense_guarded(dense_guarded(anchor, 0, n, 0, 0, 7),
                                          1, 5, 7, 0, -9, Fraction(1, 11)), anchor)
        self.assert_version(exceptional_constant, before, anchor)
        unchanged = constant_guard.guarded_affine(3, 3, 1, 200, -999)
        self.assert_version(unchanged, list(constant_guard.materialize()), anchor)

    def test_400_guarded_transforms_with_100_merges_and_80_copies(self):
        rng = random.Random(0x6A4D_2026)
        anchor = [Fraction(rng.randrange(-2, 5), rng.choice((1, 1, 2)))
                  for _ in range(21)]
        arena = Arena(anchor)
        versions = [arena.initial]
        oracles = [tuple(anchor)]
        n = len(anchor)
        scales = [-2, -1, 0, Fraction(1, 2), 1, Fraction(3, 2)]
        offsets = [-2, 0, 1, 3, Fraction(1, 3)]

        def retain(version, expected):
            self.assert_version(version, expected, anchor)
            old_index = rng.randrange(len(versions))
            self.assert_version(versions[old_index], oracles[old_index], anchor)
            versions.append(version)
            oracles.append(tuple(expected))

        for step in range(400):
            parent = rng.randrange(len(versions))
            low, high = sorted((rng.randrange(n+1), rng.randrange(n+1)))
            before = oracles[parent]
            sentinel = (before[rng.randrange(n)] if rng.randrange(3) != 0
                        else Fraction(rng.randrange(-5, 6), rng.randrange(1, 4)))
            scale, offset = rng.choice(scales), rng.choice(offsets)
            replacement = (None if rng.randrange(2) == 0 else
                           Fraction(rng.randrange(-7, 8), rng.randrange(1, 5)))
            result = versions[parent].guarded_affine(low, high, sentinel,
                                                      scale, offset, replacement)
            expected = dense_guarded(before, low, high, sentinel, scale, offset,
                                      replacement)
            with self.subTest(guarded_step=step):
                retain(result, expected)
            if step % 4 == 0:
                bi, li, ri = (rng.randrange(len(versions)) for _ in range(3))
                merged = arena.merge(versions[bi], versions[li], versions[ri])
                expected, conflicts = dense_merge(oracles[bi], oracles[li], oracles[ri])
                self.assert_mask(merged.conflicts, conflicts, n)
                retain(merged.version, expected)
            if step % 5 == 0:
                source, dest = (rng.randrange(len(versions)) for _ in range(2))
                low, high = sorted((rng.randrange(n+1), rng.randrange(n+1)))
                copied = versions[dest].copy_range(versions[source], low, high)
                expected = list(oracles[dest])
                expected[low:high] = oracles[source][low:high]
                retain(copied, expected)
        self.assertEqual(len(versions), 581)
        for version, expected in zip(versions, oracles):
            self.assert_version(version, expected, anchor)


if __name__ == "__main__":
    unittest.main()
