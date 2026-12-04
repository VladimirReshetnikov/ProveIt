#!/usr/bin/env python3
"""Independent exhaustive checks of the paper's mathematical lemmas.

This script deliberately imports no implementation module.  It uses plain
tuples, direct symbol bijections, and finite sums.  Parameters are nonnegative
integers and literals are negative integers.  Tiny finite fields deliberately
produce fingerprint collisions; the certificate tests must still succeed.

Run: python3 code/check_lemmas.py
The only standard output is a JSON report.  Any failed assertion exits nonzero.
These finite checks supplement the proofs; they are not formal verification.
"""

from __future__ import annotations

import argparse
import itertools
import json
import time
from typing import Any


Token = int
Word = tuple[Token, ...]
Code = tuple[tuple[str, int], ...]


def words(alphabet: tuple[int, ...], length: int):
    return itertools.product(alphabet, repeat=length)


def direct_bijection(left: Word, right: Word) -> bool:
    """Definition of parameterized equality, without predecessor encoding."""
    if len(left) != len(right):
        return False
    forward: dict[int, int] = {}
    backward: dict[int, int] = {}
    for a, b in zip(left, right):
        if a < 0 or b < 0:
            if a != b:
                return False
        else:
            if a in forward and forward[a] != b:
                return False
            if b in backward and backward[b] != a:
                return False
            forward[a] = b
            backward[b] = a
    return True


def canonical(word: Word) -> Code:
    last: dict[int, int] = {}
    answer: list[tuple[str, int]] = []
    for i, token in enumerate(word):
        if token < 0:
            answer.append(("literal", -token))
        else:
            answer.append(("parameter", i - last[token] if token in last else 0))
            last[token] = i
    return tuple(answer)


def predecessor_positions(word: Word) -> tuple[int | None, ...]:
    last: dict[int, int] = {}
    result: list[int | None] = []
    for i, token in enumerate(word):
        if token < 0:
            result.append(None)
        else:
            result.append(last.get(token, -1))
            last[token] = i
    return tuple(result)


def coefficients(code: Code, coordinate_bound: int) -> tuple[int, ...]:
    # Values 0..coordinate_bound are reserved for predecessor distances;
    # literal IDs start strictly above that range.
    return tuple(
        coordinate_bound + value if kind == "literal" else value
        for kind, value in code
    )


def polynomial_hash(values: tuple[int, ...], prime: int, base: int) -> int:
    result = 0
    power = 1
    for value in values:
        result = (result + value * power) % prime
        power = (power * base) % prime
    return result


def rectangle_hash(
    word: Word,
    predecessor: tuple[int | None, ...],
    clip_left: int,
    slice_left: int,
    slice_right: int,
    coordinate_bound: int,
    prime: int,
    base: int,
) -> int:
    """Weighted rectangle identity, with its ORIGINAL clipping threshold.

    The summation is over the requested slice, while predecessor membership
    is decided using clip_left, which need not equal slice_left.  We use
    absolute-position powers and explicitly normalize by base**(-slice_left).
    """
    total = 0
    for i in range(slice_left, slice_right):
        if word[i] < 0:
            total += (coordinate_bound - word[i]) * pow(base, i, prime)
        else:
            p = predecessor[i]
            assert p is not None
            if p >= clip_left:
                total += (i - p) * pow(base, i, prime)
    return (total * pow(pow(base, slice_left, prime), -1, prime)) % prime


def obstruction(left: Word, right: Word, a: Code, b: Code, offset: int) -> dict[str, Any]:
    """Return an exact witness from ANY unequal encoding position."""
    assert len(left) == len(right) and a[offset] != b[offset]
    kind_a, distance_a = a[offset]
    kind_b, distance_b = b[offset]
    if kind_a == "literal" or kind_b == "literal":
        assert left[offset] != right[offset]
        assert left[offset] < 0 or right[offset] < 0
        return {
            "kind": "literal_conflict",
            "offset": offset,
            "left_token": left[offset],
            "right_token": right[offset],
        }
    positive = [(d, side) for d, side in ((distance_a, "left"), (distance_b, "right")) if d]
    assert positive
    distance, side = min(positive)
    earlier = offset - distance
    assert 0 <= earlier < offset
    left_equal = left[earlier] == left[offset]
    right_equal = right[earlier] == right[offset]
    assert left_equal != right_equal
    assert left_equal == (side == "left")
    return {
        "kind": "equality_pattern_conflict",
        "offsets": [earlier, offset],
        "equal_side": side,
        "left_tokens": [left[earlier], left[offset]],
        "right_tokens": [right[earlier], right[offset]],
    }


def check_canonicalization_and_obstructions(max_length: int) -> dict[str, Any]:
    alphabet = (0, 1, 2, -1, -2)
    pair_count = 0
    matching_pairs = 0
    witness_count = 0
    parameter_witness_count = 0
    for length in range(max_length + 1):
        data = [(word, canonical(word)) for word in words(alphabet, length)]
        for left, a in data:
            for right, b in data:
                expected = direct_bijection(left, right)
                assert (a == b) == expected, (left, right, a, b)
                pair_count += 1
                matching_pairs += expected
                for offset in range(length):
                    if a[offset] != b[offset]:
                        witness = obstruction(left, right, a, b, offset)
                        witness_count += 1
                        parameter_witness_count += witness["kind"] == "equality_pattern_conflict"
    return {
        "alphabet": list(alphabet),
        "maximum_length": max_length,
        "ordered_pairs_checked": pair_count,
        "matching_pairs": matching_pairs,
        "arbitrary_code_mismatch_witnesses_checked": witness_count,
        "parameter_pair_witnesses_checked": parameter_witness_count,
    }


def check_three_link_locality(max_length: int) -> dict[str, Any]:
    alphabet = (0, 1, 2, -1, -2)
    substitutions = 0
    maximum_changed = 0
    example = None
    for length in range(max_length + 1):
        for before in words(alphabet, length):
            old_links = predecessor_positions(before)
            for index in range(length):
                old = before[index]
                for new in alphabet:
                    after = before[:index] + (new,) + before[index + 1 :]
                    new_links = predecessor_positions(after)
                    changed = {i for i in range(length) if old_links[i] != new_links[i]}
                    possible = {index}
                    for token in (old, new):
                        if token >= 0:
                            for j in range(index + 1, length):
                                if before[j] == token:
                                    possible.add(j)
                                    break
                    assert changed <= possible, (before, index, new, changed, possible)
                    assert len(changed) <= 3
                    substitutions += 1
                    maximum_changed = max(maximum_changed, len(changed))
                    if len(changed) == 3 and example is None:
                        example = {
                            "before": before,
                            "index": index,
                            "replacement": new,
                            "after": after,
                            "changed_positions": sorted(changed),
                            "before_links": old_links,
                            "after_links": new_links,
                        }
    assert maximum_changed == 3
    return {
        "maximum_length": max_length,
        "substitutions_checked": substitutions,
        "maximum_changed_links": maximum_changed,
        "three_change_example": example,
    }


def check_rectangle_formula(max_length: int, coordinate_bound: int) -> dict[str, Any]:
    alphabet = (0, 1, 2, -1, -2)
    fields = [(11, base) for base in (1, 2, 3, 5, 10)] + [(101, 7)]
    comparisons = 0
    windows = 0
    for length in range(max_length + 1):
        for word in words(alphabet, length):
            previous = predecessor_positions(word)
            for left in range(length + 1):
                for right in range(left, length + 1):
                    values = coefficients(canonical(word[left:right]), coordinate_bound)
                    windows += 1
                    for prime, base in fields:
                        expected = polynomial_hash(values, prime, base)
                        actual = rectangle_hash(word, previous, left, left, right, coordinate_bound, prime, base)
                        assert actual == expected, (word, left, right, prime, base, actual, expected)
                        comparisons += 1
    return {
        "maximum_length": max_length,
        "windows_checked": windows,
        "field_and_base_pairs": fields,
        "weighted_identity_checks": comparisons,
    }


def check_collisions_and_bisection(max_length: int, coordinate_bound: int) -> dict[str, Any]:
    """Exhaust all paired windows of short source words and all nonzero bases."""
    alphabet = (0, 1, -1, -2)
    prime = 11
    # Each descriptor preserves the source and its ORIGINAL window boundary.
    groups: dict[int, list[dict[str, Any]]] = {i: [] for i in range(1, max_length + 1)}
    for source_length in range(1, max_length + 1):
        for source in words(alphabet, source_length):
            predecessor = predecessor_positions(source)
            for left in range(source_length):
                for right in range(left + 1, source_length + 1):
                    window = source[left:right]
                    code = canonical(window)
                    groups[len(window)].append({
                        "source": source,
                        "previous": predecessor,
                        "left": left,
                        "right": right,
                        "window": window,
                        "code": code,
                        "values": coefficients(code, coordinate_bound),
                    })
    comparisons = 0
    unequal_hash_certificates = 0
    false_positives = 0
    maximum_depth = 0
    collision_example = None
    pure_parameter_collision_example = None
    for base in range(1, prime):
        for length, descriptors in groups.items():
            for entry in descriptors:
                entry["hash"] = polynomial_hash(entry["values"], prime, base)
            for a in descriptors:
                for b in descriptors:
                    comparisons += 1
                    if a["hash"] == b["hash"]:
                        if a["code"] != b["code"]:
                            false_positives += 1
                            if collision_example is None or (collision_example["base"] == 1 and base > 1):
                                collision_example = {
                                    "prime": prime,
                                    "base": base,
                                    "left_source": a["source"],
                                    "left_window": [a["left"], a["right"]],
                                    "right_source": b["source"],
                                    "right_window": [b["left"], b["right"]],
                                    "left_code": a["code"],
                                    "right_code": b["code"],
                                    "equal_fingerprint": a["hash"],
                                    "direct_bijection": direct_bijection(a["window"], b["window"]),
                                }
                            if (pure_parameter_collision_example is None
                                    and 2 <= base <= prime - 2
                                    and all(token >= 0 for token in a["window"] + b["window"])):
                                pure_parameter_collision_example = {
                                    "prime": prime,
                                    "base": base,
                                    "left_window_tokens": a["window"],
                                    "right_window_tokens": b["window"],
                                    "left_code": a["code"],
                                    "right_code": b["code"],
                                    "equal_fingerprint": a["hash"],
                                    "direct_bijection": direct_bijection(a["window"], b["window"]),
                                }
                        continue
                    lo, hi = 0, length
                    depth = 0
                    while hi - lo > 1:
                        middle = (lo + hi) // 2
                        left_a = rectangle_hash(
                            a["source"], a["previous"], a["left"], a["left"] + lo,
                            a["left"] + middle, coordinate_bound, prime, base,
                        )
                        left_b = rectangle_hash(
                            b["source"], b["previous"], b["left"], b["left"] + lo,
                            b["left"] + middle, coordinate_bound, prime, base,
                        )
                        if left_a != left_b:
                            hi = middle
                        else:
                            lo = middle
                        # The chosen child's hash must differ regardless of
                        # collisions in the unchosen child.
                        child_a = rectangle_hash(
                            a["source"], a["previous"], a["left"], a["left"] + lo,
                            a["left"] + hi, coordinate_bound, prime, base,
                        )
                        child_b = rectangle_hash(
                            b["source"], b["previous"], b["left"], b["left"] + lo,
                            b["left"] + hi, coordinate_bound, prime, base,
                        )
                        assert child_a != child_b
                        depth += 1
                    assert a["code"][lo] != b["code"][lo]
                    obstruction(a["window"], b["window"], a["code"], b["code"], lo)
                    unequal_hash_certificates += 1
                    maximum_depth = max(maximum_depth, depth)
    assert false_positives > 0 and collision_example is not None
    assert not collision_example["direct_bijection"]
    if max_length >= 3:
        assert pure_parameter_collision_example is not None
        assert not pure_parameter_collision_example["direct_bijection"]
    # Why certificates must retain the original clip threshold:
    aa, ab = (0, 0), (0, 1)
    assert not direct_bijection(aa, ab)
    assert direct_bijection(aa[:1], ab[:1]) and direct_bijection(aa[1:], ab[1:])
    return {
        "source_alphabet": list(alphabet),
        "maximum_source_length": max_length,
        "prime": prime,
        "bases_checked": list(range(1, prime)),
        "paired_window_and_base_checks": comparisons,
        "deterministic_negative_certificates_checked": unequal_hash_certificates,
        "maximum_bisection_depth": maximum_depth,
        "deliberate_false_positive_hash_comparisons": false_positives,
        "collision_example": collision_example,
        "pure_parameter_collision_example": pure_parameter_collision_example,
        "fingerprint_model": "One scalar canonical-code channel and one tiny-field base deliberately expose collisions; exact witnesses use no fingerprints.",
        "reclipping_counterexample": {
            "left": aa,
            "right": ab,
            "split_at": 1,
            "whole_parameterized_equal": False,
            "freshly_encoded_left_halves_equal": True,
            "freshly_encoded_right_halves_equal": True,
            "explanation": "Re-encoding a half resets its first occurrence and destroys the parent's additive fingerprint identity.",
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true", help="Smaller exhaustive domains, preserving collision and three-link tests.")
    args = parser.parse_args()
    started = time.perf_counter()
    coordinate_bound = 6
    result = {
        "status": "passed",
        "method": "Independent exhaustive finite-domain mathematical checks; no implementation imports.",
        "formal_verification": False,
        "coordinate_bound": coordinate_bound,
        "canonicalization_and_obstructions": check_canonicalization_and_obstructions(3 if args.quick else 4),
        "three_link_locality": check_three_link_locality(4 if args.quick else 6),
        "weighted_rectangle_formula": check_rectangle_formula(3 if args.quick else 5, coordinate_bound),
        "collisions_and_exact_certificates": check_collisions_and_bisection(2 if args.quick else 3, coordinate_bound),
    }
    result["elapsed_seconds"] = round(time.perf_counter() - started, 6)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
