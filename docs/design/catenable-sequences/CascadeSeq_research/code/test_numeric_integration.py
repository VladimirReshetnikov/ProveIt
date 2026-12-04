"""Independent numeric integration oracle for CascadeSeq.

Run ``python test_numeric_integration.py`` for a deterministic JSON report, or
``python -m unittest test_numeric_integration``.  Expected values are computed
by explicit finite prefix sums and polynomial evaluation, never by the tag
composition, restriction, reversal, or summary formulas being tested.

Modular test inputs are canonical immutable tuples.  This is the construction
contract used by the artifact: the generic rope retains user values verbatim,
whereas policy arithmetic returns canonical residues.
"""

from __future__ import annotations

import json
import random
import unittest
from collections import Counter
from math import comb

from context_rope import Rope
from jet_actions import JetActions, Summary, Tag


def canonical(values, modulus):
    return tuple(values) if modulus is None else tuple(x % modulus for x in values)


def literal_action(values, tag: Tag, q: int, modulus):
    """Evaluate each scan by a literal loop over the expanded finite sequence."""
    if not values:
        return []
    powers = []
    for channel in range(q + 1):
        column = [v[channel] for v in values]
        scans = [column]
        for _ in range(q - channel):
            running = 0
            output = []
            for value in scans[-1]:
                running += value
                if modulus is not None:
                    running %= modulus
                output.append(running)
            scans.append(output)
        powers.append(scans)
    output = []
    for i in range(len(values)):
        element = []
        for a in range(q + 1):
            value = sum(
                coefficient * powers[b][k][i]
                for b in range(a + 1)
                for k, coefficient in enumerate(tag.A[a][b])
            )
            value += sum(c * comb(i + t, t) for t, c in enumerate(tag.p[a]))
            element.append(value)
        output.append(canonical(element, modulus))
    return output


def literal_summary(values, q: int, modulus):
    if not values:
        return None
    jets = []
    for channel in range(q + 1):
        column = [v[channel] for v in values]
        row = []
        for _ in range(q - channel + 1):
            running = 0
            output = []
            for value in column:
                running += value
                if modulus is not None:
                    running %= modulus
                output.append(running)
            column = output
            row.append(column[-1])
        jets.append(tuple(row))
    return Summary(len(values), tuple(jets))


def random_dense_tag(policy, rng):
    q = policy.q
    A = [
        [[rng.randrange(-2, 3) for _ in range(a - b + 1)] for b in range(a + 1)]
        for a in range(q + 1)
    ]
    # Force many singular transformations instead of testing only automorphisms.
    if rng.randrange(2) == 0:
        a = rng.randrange(q + 1)
        A[a][a][0] = 0
    p = [[rng.randrange(-2, 3) for _ in range(a + 1)] for a in range(q + 1)]
    return policy.make_tag(A, p)


def run_integration(steps_per_experiment=500):
    counts = Counter()
    max_length = 0
    max_height = 0

    def verify(rope, expected, q, modulus):
        nonlocal max_length, max_height
        assert rope.to_list() == expected, (q, modulus, "expanded values")
        counts["full_value_comparisons"] += 1
        assert rope.summary == literal_summary(expected, q, modulus), (
            q, modulus, "cached jets"
        )
        counts["summary_comparisons"] += 1
        rope.audit()
        counts["structural_audits"] += 1
        max_length = max(max_length, len(rope))
        max_height = max(max_height, rope.height)

    for q in range(1, 5):
        for modulus in (None, 6, 8):
            counts["experiments"] += 1
            policy = JetActions(q, modulus)
            rng = random.Random(819031 + 1000 * q + (modulus or 0))

            def value():
                return canonical([rng.randrange(-6, 7) for _ in range(q + 1)], modulus)

            initial = [value() for _ in range(17)]
            original = Rope.from_values(policy, initial)

            # A singular action erases all local channels while outputting
            # higher-order scans of the original source.  Reversal must use
            # original input jets, which cannot be recovered by matrix inverse.
            A = [[[0] * (a - b + 1) for b in range(a + 1)] for a in range(q + 1)]
            for a in range(1, q + 1):
                A[a][0][a] = 1
            singular = policy.make_tag(A)
            acted = original.apply(singular).reverse()
            expected = literal_action(initial, singular, q, modulus)[::-1]
            verify(acted, expected, q, modulus)
            for cut in range(len(initial) + 1):
                left, right = acted.split(cut)
                verify(left, expected[:cut], q, modulus)
                verify(right, expected[cut:], q, modulus)
                verify(left.concat(right), expected, q, modulus)
                counts["deterministic_split_points"] += 1
            verify(original, initial, q, modulus)

            # Shared subtrees occur at different cumulative contexts.  The
            # correct numerical scan outputs therefore differ by occurrence.
            block_values = [value() for _ in range(3)]
            repeated = Rope.from_values(policy, block_values)
            repeated_values = list(block_values)
            for _ in range(6):
                repeated = repeated.concat(repeated)
                repeated_values += repeated_values
            tag = policy.scan_shear(q, 0, q, 2)
            transformed = repeated.apply(tag).reverse()
            transformed_values = literal_action(repeated_values, tag, q, modulus)[::-1]
            verify(transformed, transformed_values, q, modulus)
            for cut in (0, 1, 3, 57, 96, 191, 192):
                left, right = transformed.split(cut)
                verify(left, transformed_values[:cut], q, modulus)
                verify(right, transformed_values[cut:], q, modulus)
                counts["aliased_split_points"] += 1
            verify(repeated, repeated_values, q, modulus)

            versions = [(original, initial), (acted, expected)]
            for _ in range(steps_per_experiment):
                rope, xs = rng.choice(versions)
                op = rng.randrange(10)
                if op == 0:
                    tag = random_dense_tag(policy, rng)
                    rope = rope.apply(tag)
                    xs = literal_action(xs, tag, q, modulus)
                    counts["whole_dense_actions"] += 1
                elif op == 1:
                    rope, xs = rope.reverse(), xs[::-1]
                    counts["reversals"] += 1
                elif op == 2:
                    i = rng.randrange(len(xs) + 1)
                    j = rng.randrange(i, len(xs) + 1)
                    tag = random_dense_tag(policy, rng)
                    rope = rope.apply_range(i, j, tag)
                    xs = xs[:i] + literal_action(xs[i:j], tag, q, modulus) + xs[j:]
                    counts["range_dense_actions"] += 1
                elif op == 3:
                    other, ys = rng.choice(versions)
                    if len(xs) + len(ys) <= 160:
                        rope, xs = rope.concat(other), xs + ys
                        counts["concatenations"] += 1
                    else:
                        rope, xs = rope.reverse(), xs[::-1]
                        counts["reversals"] += 1
                elif op == 4:
                    cut = rng.randrange(len(xs) + 1)
                    left, right = rope.split(cut)
                    verify(left, xs[:cut], q, modulus)
                    verify(right, xs[cut:], q, modulus)
                    if rng.randrange(2):
                        rope, xs = left, xs[:cut]
                    else:
                        rope, xs = right, xs[cut:]
                    counts["random_split_points"] += 1
                elif op == 5 and xs:
                    i = rng.randrange(len(xs))
                    replacement = value()
                    rope, xs = rope.set(i, replacement), xs[:i] + [replacement] + xs[i + 1:]
                    counts["assignments"] += 1
                elif op == 6:
                    entry = value()
                    rope, xs = rope.prepend(entry), [entry] + xs
                    counts["prepends"] += 1
                elif op == 7:
                    entry = value()
                    rope, xs = rope.append(entry), xs + [entry]
                    counts["appends"] += 1
                elif op == 8:
                    i = rng.randrange(len(xs) + 1)
                    j = rng.randrange(i, len(xs) + 1)
                    rope, xs = rope.slice(i, j), xs[i:j]
                    counts["slices"] += 1
                else:
                    dst = rng.randrange(1, q + 1)
                    src = rng.randrange(dst)
                    order = rng.randrange(1, dst - src + 1)
                    tag = policy.replace_with_scan(dst, src, order, rng.randrange(-2, 3))
                    rope, xs = rope.apply(tag), literal_action(xs, tag, q, modulus)
                    counts["singular_scan_replacements"] += 1
                verify(rope, xs, q, modulus)
                counts["random_operations"] += 1
                if xs:
                    index = rng.randrange(len(xs))
                    assert rope.get(index) == xs[index]
                    counts["indexed_observations"] += 1
                old_rope, old_values = rng.choice(versions)
                assert old_rope.to_list() == old_values
                counts["historical_observations"] += 1
                versions.append((rope, xs))
                if len(versions) > 90:
                    versions.pop(rng.randrange(len(versions) - 1))
            for rope, xs in versions:
                verify(rope, xs, q, modulus)
                counts["retained_version_checks"] += 1

    return {
        "status": "passed",
        "oracle": "literal expanded prefix sums and direct binomial evaluation",
        "q_values": [1, 2, 3, 4],
        "coefficient_rings": ["integers", "Z/6Z", "Z/8Z"],
        "steps_per_experiment": steps_per_experiment,
        "counts": dict(sorted(counts.items())),
        "max_expanded_length": max_length,
        "max_height": max_height,
        "construction_contract": "immutable tuples; canonical residues for modular inputs",
    }


class NumericIntegrationTests(unittest.TestCase):
    def test_mixed_numeric_histories(self):
        report = run_integration()
        self.assertEqual(report["status"], "passed")
        self.assertEqual(report["counts"]["random_operations"], 6000)


if __name__ == "__main__":
    print(json.dumps(run_integration(), indent=2, sort_keys=True))
