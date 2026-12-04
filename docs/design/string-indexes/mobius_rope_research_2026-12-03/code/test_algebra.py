"""Independent exact algebra, completeness, seam, and LCP checks.

Run with ``python3 test_algebra.py`` or unittest discovery.  Exhaustive
finite-field orbit labels are computed by enumerating all invertible
2-by-2 matrices, not by using the encoder or the frame witness.
"""

from __future__ import annotations

import itertools
import json
import random
import unittest
from fractions import Fraction

from projective import (
    QQ,
    PrimeField,
    all_points,
    apply_matrix,
    compose_matrices,
    cross_ratio,
    encode,
    encode_with_state,
    enumerate_pgl2,
    equivalent,
    first_distinct,
    frame_map,
    identity_matrix,
    inverse_matrix,
    naive_lcp,
    normalize_matrix,
    seam_positions,
    step,
    transform,
    triple_normalizer,
    witness,
)


COUNTS: dict[str, int] = {}


def count(label: str, amount: int = 1) -> None:
    COUNTS[label] = COUNTS.get(label, 0) + amount


def common_prefix(left, right):
    answer = 0
    for x, y in zip(left, right):
        if x != y:
            break
        answer += 1
    return answer


class ProjectiveAlgebraTests(unittest.TestCase):
    def test_field_validation_and_degenerate_inputs(self):
        for modulus in (0, 1, 4, 9, 15):
            with self.assertRaises(ValueError):
                PrimeField(modulus)
        self.assertEqual(PrimeField(7).scalar(Fraction(3, 2)), 5)
        with self.assertRaises(ZeroDivisionError):
            PrimeField(5).scalar(Fraction(1, 5))
        with self.assertRaises(ValueError):
            normalize_matrix((1, 2, 2, 4))
        with self.assertRaises(ValueError):
            triple_normalizer(0, 0, 1)
        with self.assertRaises(ValueError):
            encode((1, 2), initial=(0, 0))
        with self.assertRaises(ValueError):
            encode((1, 2), initial=(0, 1, 2, 3))
        self.assertEqual(encode(()), ())
        self.assertIsNotNone(witness((), ()))
        self.assertIsNone(witness((), (None,)))
        self.assertEqual(naive_lcp((), (None,)), 0)

    def test_poles_and_matrix_conventions(self):
        inversion = (0, 1, 1, 0)
        self.assertIsNone(apply_matrix(inversion, 0))
        self.assertEqual(apply_matrix(inversion, None), 0)
        self.assertEqual(apply_matrix(inversion, 2), Fraction(1, 2))
        left, right = (2, 1, 1, 1), (1, -3, 0, 1)
        for point in (None, 0, 1, 2, 3, 4, Fraction(2, 7)):
            self.assertEqual(
                apply_matrix(compose_matrices(left, right), point),
                apply_matrix(left, apply_matrix(right, point)),
            )
            self.assertEqual(apply_matrix(inverse_matrix(left), apply_matrix(left, point)), point)
        self.assertEqual(normalize_matrix((2, 4, 6, 10)), normalize_matrix((-1, -2, -3, -5)))

    def test_all_small_field_frames_and_groups(self):
        for prime in (2, 3, 5, 7):
            field = PrimeField(prime)
            points = all_points(field)
            group = tuple(enumerate_pgl2(field))
            self.assertEqual(len(group), prime * (prime * prime - 1))
            actions = {transform(points, matrix, field) for matrix in group}
            self.assertEqual(len(actions), len(group))
            for matrix in group:
                self.assertEqual(set(transform(points, matrix, field)), set(points))
                self.assertEqual(compose_matrices(matrix, inverse_matrix(matrix, field), field), identity_matrix(field))
                count("finite_group_elements_checked")
            for a, b, c in itertools.permutations(points, 3):
                matrix = triple_normalizer(a, b, c, field)
                self.assertEqual(transform((a, b, c), matrix, field), (None, 0, 1))
                for x in points:
                    coordinate = cross_ratio(x, a, b, c, field)
                    self.assertEqual(coordinate, apply_matrix(matrix, x, field))
                    if x not in (a, b, c):
                        self.assertNotIn(coordinate, (None, 0, 1))
                count("finite_frames_checked")

    def test_encoding_equals_full_pgl2_orbit_partition(self):
        """Both directions, exhaustively; the oracle is the complete group."""
        for prime, maximum_length in ((2, 6), (3, 5), (5, 4)):
            field = PrimeField(prime)
            points = all_points(field)
            point_rank = {x: i for i, x in enumerate(points)}
            group = tuple(enumerate_pgl2(field))
            permutations = tuple(
                tuple(point_rank[apply_matrix(matrix, x, field)] for x in points)
                for matrix in group
            )
            for length in range(maximum_length + 1):
                code_to_orbit = {}
                orbit_to_code = {}
                orbit_representative = {}
                for indices in itertools.product(range(len(points)), repeat=length):
                    sequence = tuple(points[i] for i in indices)
                    code = encode(sequence, field)
                    orbit = min(tuple(action[i] for i in indices) for action in permutations)
                    if code in code_to_orbit:
                        self.assertEqual(code_to_orbit[code], orbit)
                    if orbit in orbit_to_code:
                        self.assertEqual(orbit_to_code[orbit], code)
                    code_to_orbit[code] = orbit
                    orbit_to_code[orbit] = code
                    representative = orbit_representative.setdefault(orbit, sequence)
                    matrix = witness(representative, sequence, field)
                    self.assertIsNotNone(matrix)
                    self.assertEqual(transform(representative, matrix, field), sequence)
                    count("exhaustive_words_in_orbit_partition")
                self.assertEqual(len(code_to_orbit), len(orbit_to_code))
                if length == 4:
                    self.assertEqual(len(orbit_to_code), {2: 14, 3: 15, 5: 17}[prime])
                count("finite_word_orbits", len(orbit_to_code))

    def test_seam_support_for_every_small_word_and_initial_state(self):
        field = PrimeField(3)
        points = all_points(field)
        states = [()]
        for length in (1, 2, 3):
            states.extend(itertools.permutations(points, length))
        for length in range(6):
            for word in itertools.product(points, repeat=length):
                base_code, base_tail = encode_with_state(word, field)
                allowed = set(seam_positions(word, field=field))
                right_values = set(word)
                for state in states:
                    context_code, context_tail = encode_with_state(word, field, initial=state)
                    changed = {i for i, (x, y) in enumerate(zip(base_code, context_code)) if x != y}
                    self.assertLessEqual(changed, allowed)
                    self.assertLessEqual(len(changed), 3)
                    # The initial state is realized by reading reversed(state).
                    # r(X) = min(3, number of distinct values) therefore gives
                    # the exact, not merely upper-bounded, repair count.
                    r_left = len(state)
                    r_right = len(allowed)
                    r_join = min(3, len(set(state) | right_values))
                    self.assertEqual(len(changed), r_left + r_right - r_join)
                    count("exhaustive_exact_seam_count_checks")
                    if len(first_distinct(word, field=field)) == 3:
                        self.assertEqual(context_tail, base_tail)
                    count("exhaustive_word_state_seam_checks")

    def test_seam_three_positions_can_be_far_apart_and_bound_is_sharp(self):
        left = (5, 6, 7)
        right = (1, 1, 1, 2, 1, 2, 3)
        left_code, state = encode_with_state(left)
        right_code = encode(right)
        continued = encode(right, initial=state)
        differences = tuple(i for i, (a, b) in enumerate(zip(right_code, continued)) if a != b)
        self.assertEqual(differences, (0, 3, 6))
        self.assertEqual(seam_positions(right), differences)
        self.assertEqual(encode(left + right), left_code + continued)

    def test_lcp_against_full_finite_group(self):
        field = PrimeField(3)
        points = all_points(field)
        group_actions = tuple(
            {x: apply_matrix(matrix, x, field) for x in points}
            for matrix in enumerate_pgl2(field)
        )
        words = tuple(itertools.product(points, repeat=3))
        for left in words:
            images = tuple(tuple(action[x] for x in left) for action in group_actions)
            for right in words:
                oracle = max(common_prefix(image, right) for image in images)
                actual = naive_lcp(left, right, field)
                self.assertEqual(actual, oracle)
                self.assertEqual(common_prefix(encode(left, field), encode(right, field)), oracle)
                self.assertEqual(equivalent(left, right, field), oracle == len(left))
                count("exhaustive_pair_lcp_checks")

    def test_long_random_finite_lcp_against_full_group(self):
        rng = random.Random(0xC05A710)
        field = PrimeField(5)
        points = all_points(field)
        actions = tuple(
            {x: apply_matrix(matrix, x, field) for x in points}
            for matrix in enumerate_pgl2(field)
        )
        for _ in range(500):
            left = tuple(rng.choice(points) for _ in range(rng.randrange(1, 33)))
            right = [rng.choice(points) for _ in range(rng.randrange(1, 33))]
            # Deliberately include long agreeing prefixes and late failures.
            selected_action = rng.choice(actions)
            prefix_length = rng.randrange(min(len(left), len(right)) + 1)
            right[:prefix_length] = [selected_action[x] for x in left[:prefix_length]]
            oracle = max(common_prefix(tuple(action[x] for x in left), right) for action in actions)
            self.assertEqual(naive_lcp(left, right, field), oracle)
            self.assertEqual(common_prefix(encode(left, field), encode(right, field)), oracle)
            count("random_finite_lcp_checks")

    def test_exact_rational_invariance_witnesses_and_contexts(self):
        rng = random.Random(0xA1CEB4A)
        for _ in range(150):
            alphabet = (None, -3, -1, 0, 1, 2, 7, Fraction(2, 3), Fraction(-4, 5))
            word = tuple(rng.choice(alphabet) for _ in range(rng.randrange(40)))
            while True:
                raw_matrix = tuple(rng.randrange(-4, 5) for _ in range(4))
                try:
                    matrix = normalize_matrix(raw_matrix)
                    break
                except ValueError:
                    continue
            image = transform(word, matrix)
            self.assertEqual(encode(word), encode(image))
            recovered = witness(word, image)
            self.assertIsNotNone(recovered)
            self.assertEqual(transform(word, recovered), image)
            self.assertEqual(naive_lcp(word, image), len(word))
            if len(first_distinct(word)) == 3:
                self.assertEqual(recovered, matrix)
            cut = rng.randrange(len(word) + 1)
            left, right = word[:cut], word[cut:]
            left_code, state = encode_with_state(left)
            right_code = encode(right, initial=state)
            self.assertEqual(encode(word), left_code + right_code)
            self.assertLessEqual(
                {i for i, (a, b) in enumerate(zip(encode(right), right_code)) if a != b},
                set(seam_positions(right)),
            )
            # State has a direct combinatorial definition independent of ratios.
            self.assertEqual(encode_with_state(word)[1], first_distinct(reversed(word)))
            count("random_rational_invariance_and_seam_checks")

    def test_partial_frames_and_repetitions(self):
        cases = (
            ((), ()),
            ((1,), (None,)),
            ((0, 0, 0), (3, 3, 3)),
            ((0, 1, 0, 1, 0), (None, 5, None, 5, None)),
            ((None, 0, 1), (2, 3, 4)),
        )
        for left, right in cases:
            self.assertIsNotNone(witness(left, right))
            self.assertEqual(encode(left), encode(right))
            self.assertEqual(naive_lcp(left, right), len(left))
        self.assertIsNone(witness((0, 0), (0, 1)))
        self.assertIsNone(witness((0, 1), (0, 0)))
        self.assertEqual(naive_lcp((0, 1, 0), (None, 2, 2)), 2)
        self.assertEqual(step((0, 1, 2), 1), (("R", 1), (Fraction(1), Fraction(0), Fraction(2))))
        self.assertEqual(transform((0, 1), frame_map((0, 1), (None, 7))), (None, 7))


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(ProjectiveAlgebraTests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    print(json.dumps({"tests_run": result.testsRun, "passed": result.wasSuccessful(), "case_counts": COUNTS}, sort_keys=True))
    raise SystemExit(0 if result.wasSuccessful() else 1)
