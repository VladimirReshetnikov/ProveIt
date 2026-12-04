"""Independent exact checks for the frozen projective LCE implementation.

Run from any directory with Python 3.10+:

    python code/test_static.py --output results/static_checks.json

The short-word oracle explicitly maximizes ordinary prefix agreement over
all projective permutations of a small finite line.  It does not compare
canonical codes.  Other suites separately verify suffix arrays, blocked
RMQ and slice-repair frontiers before testing longer rational/finite-field
tracks against the independent direct projective-prefix oracle.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import random
import time

from projective import (
    QQ,
    PrimeField,
    all_points,
    apply_matrix,
    encode,
    enumerate_pgl2,
    naive_lcp,
    normalize_matrix,
    seam_positions,
    transform,
)
from static_index import BlockedRMQ, StaticProjectiveLCE, suffix_array, suffix_frontiers


def literal_lcp(a, b):
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y:
            return i
    return min(len(a), len(b))


def check_suffix_arrays():
    count = pairs = 0
    for n in range(7):
        for word in product(range(3), repeat=n):
            tokens = tuple(("X", x) for x in word)
            sa, rank, lcp = suffix_array(tokens)
            expected = sorted(range(n), key=lambda i: tokens[i:])
            assert sa == expected, (word, sa, expected)
            assert all(rank[start] == j for j, start in enumerate(sa))
            assert lcp == [0] + [literal_lcp(tokens[sa[j - 1]:], tokens[sa[j]:]) for j in range(1, n)] if n else lcp == []
            rmq = BlockedRMQ(lcp)
            for a in range(n):
                for b in range(a + 1, n):
                    lo, hi = sorted((rank[a], rank[b]))
                    assert rmq.minimum(lo + 1, hi) == literal_lcp(tokens[a:], tokens[b:])
                    pairs += 1
            count += 1
    return {"words": count, "raw_suffix_pairs": pairs}


def check_rmq(rng):
    arrays = queries = 0
    storage = []
    for n in list(range(1, 81)) + [127, 128, 129, 255, 256, 257, 1024, 4097]:
        samples = [
            [rng.randrange(-5, 6) for _ in range(n)],
            list(range(n)),
            list(range(n, 0, -1)),
            [7] * n,
        ]
        for values in samples:
            q = BlockedRMQ(values)
            if n <= 80:
                intervals = ((a, b) for a in range(n) for b in range(a, n))
            else:
                intervals = (tuple(sorted((rng.randrange(n), rng.randrange(n)))) for _ in range(1500))
            for a, b in intervals:
                assert q.minimum(a, b) == min(values[a:b + 1]), (n, a, b, values)
                queries += 1
            assert q.storage_words() <= 12 * n + 8
            arrays += 1
        storage.append({"n": n, "block_size": q.block_size, "array_cells": q.storage_words()})
    return {"arrays": arrays, "interval_queries": queries, "largest_storage": storage[-1]}


def check_frontiers():
    words = suffixes = repairs = 0
    field = PrimeField(3)
    for n in range(7):
        for word in product(all_points(field), repeat=n):
            frontiers = suffix_frontiers(word)
            raw = encode(word, field)
            for start in range(n + 1):
                expected = tuple(start + j for j in seam_positions(word[start:], field=field))
                assert frontiers[start] == expected
                suffixes += 1
                for end in range(start, n + 1):
                    corrected = list(raw[start:end])
                    for absolute in frontiers[start]:
                        if absolute < end:
                            corrected[absolute - start] = ("N",)
                    assert tuple(corrected) == encode(word[start:end], field)
                    repairs += 1
            words += 1
    return {"words": words, "suffix_frontiers": suffixes, "slice_repairs": repairs}


def check_small_group_oracle():
    field = PrimeField(3)
    alphabet = all_points(field)
    words = [word for n in range(5) for word in product(alphabet, repeat=n)]
    index = StaticProjectiveLCE(words, field)
    matrices = tuple(enumerate_pgl2(field))
    permutations = tuple({x: apply_matrix(matrix, x, field) for x in alphabet} for matrix in matrices)
    images = [[tuple(perm[x] for x in word) for perm in permutations] for word in words]
    queries = 0
    for a, x in enumerate(words):
        for b, y in enumerate(words):
            expected = max(literal_lcp(image, y) for image in images[a])
            result = index.lce(a, 0, b, 0)
            assert result == expected, (x, y, result, expected)
            assert index.last_raw_calls <= 3
            queries += 1
    return {"words": len(words), "group_elements": len(matrices), "independent_orbit_queries": queries, **index.statistics()}


def check_context_slices(rng):
    field = PrimeField(5)
    alphabet = all_points(field)
    sequences = [(), (None,), (0,) * 31, (0, 1) * 17]
    for _ in range(90):
        sequences.append(tuple(rng.choice(alphabet) for _ in range(rng.randrange(2, 80))))
    matrices = tuple(enumerate_pgl2(field))
    for source in list(sequences[4:34]):
        matrix = rng.choice(matrices)
        prefix = tuple(rng.choice(alphabet) for _ in range(rng.randrange(1, 8)))
        suffix = tuple(rng.choice(alphabet) for _ in range(rng.randrange(1, 8)))
        sequences.append(prefix + transform(source, matrix, field) + suffix)
    index = StaticProjectiveLCE(sequences, field)
    queries = 0
    for _ in range(25000):
        a, b = rng.randrange(len(sequences)), rng.randrange(len(sequences))
        x, y = sequences[a], sequences[b]
        s, t = rng.randrange(len(x) + 1), rng.randrange(len(y) + 1)
        limit = rng.randrange(100) if rng.randrange(2) else None
        end = min(len(x) - s, len(y) - t)
        if limit is not None:
            end = min(end, limit)
        expected = naive_lcp(x[s:s + end], y[t:t + end], field)
        result = index.lce(a, s, b, t, limit)
        assert result == expected, (a, s, b, t, limit, result, expected)
        assert index.last_raw_calls <= 3
        queries += 1
    return {"independent_slice_queries": queries, **index.statistics()}


def check_rationals(rng):
    alphabet = (None, Fraction(-3, 2), Fraction(-1), Fraction(0), Fraction(1, 2), Fraction(1), Fraction(5, 3), Fraction(2))
    sequences = []
    for _ in range(24):
        source = tuple(rng.choice(alphabet) for _ in range(rng.randrange(5, 70)))
        while True:
            try:
                matrix = normalize_matrix(tuple(rng.randrange(-4, 5) for _ in range(4)), QQ)
                break
            except ValueError:
                pass
        sequences.extend((source, (None, Fraction(77)) + transform(source, matrix, QQ) + (Fraction(-99),)))
    index = StaticProjectiveLCE(sequences, QQ)
    queries = 0
    for a in range(0, len(sequences), 2):
        length = len(sequences[a])
        for start in range(length + 1):
            assert index.lce(a, start, a + 1, start + 2, length - start) == length - start
            assert index.last_raw_calls <= 3
            queries += 1
    for _ in range(3500):
        a, b = rng.randrange(len(sequences)), rng.randrange(len(sequences))
        s, t = rng.randrange(len(sequences[a]) + 1), rng.randrange(len(sequences[b]) + 1)
        expected = naive_lcp(sequences[a][s:], sequences[b][t:], QQ)
        assert index.lce(a, s, b, t) == expected
        assert index.last_raw_calls <= 3
        queries += 1
    return {"independent_rational_queries": queries, **index.statistics()}


def check_scaling():
    field = PrimeField(3)
    matrix = (1, 1, 1, 2)
    rows = []
    for n in (64, 256, 1024, 4096, 16384):
        quarter = n // 4
        source = (0,) * quarter + (1,) * quarter + (2,) * quarter + (None,) * quarter
        target = transform(source, matrix, field)
        index = StaticProjectiveLCE((source, (2, None, 1) + target), field)
        assert index.lce(0, 0, 1, 3, n) == n
        assert index.last_raw_calls == 3, (n, index.last_raw_calls)
        rows.append({"slice_length": n, "raw_lce_calls": index.last_raw_calls, "exception_checks": index.last_exception_checks, "rmq_array_cells": index.rmq.storage_words(), "tape_length": len(index.tokens)})
    return rows


def check_witnesses(rng):
    queries = 0
    for field in (PrimeField(2), PrimeField(3), PrimeField(101), QQ):
        alphabet = all_points(field) if isinstance(field, PrimeField) else (None, Fraction(-2), Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3))
        sequences = [(), (None,), (0, 0, 0), (None, 0) * 9]
        for _ in range(20):
            sequences.append(tuple(rng.choice(alphabet) for _ in range(rng.randrange(1, 25))))
        index = StaticProjectiveLCE(sequences, field)
        for _ in range(600):
            a, b = rng.randrange(len(sequences)), rng.randrange(len(sequences))
            s, t = rng.randrange(len(sequences[a]) + 1), rng.randrange(len(sequences[b]) + 1)
            cap = rng.randrange(30)
            length, matrix = index.matching_prefix(a, s, b, t, cap)
            maximum = min(cap, len(sequences[a]) - s, len(sequences[b]) - t)
            assert length == naive_lcp(sequences[a][s:s + maximum], sequences[b][t:t + maximum], field)
            assert transform(sequences[a][s:s + length], matrix, field) == sequences[b][t:t + length]
            if length < maximum:
                assert apply_matrix(matrix, sequences[a][s + length], field) != sequences[b][t + length]
            assert index.last_raw_calls <= 3
            queries += 1
    return {"exact_prefix_witnesses": queries, "fields": ["F_2", "F_3", "F_101", "Q"]}


def check_validation():
    empty = StaticProjectiveLCE([()], QQ)
    assert empty.lce(0, 0, 0, 0) == 0
    index = StaticProjectiveLCE([(0, 1, 2)], QQ)
    for args, exception in [((0, -1, 0, 0), IndexError), ((0, 4, 0, 0), IndexError), ((1, 0, 0, 0), IndexError), ((0, 0, 0, 0, -1), ValueError)]:
        try:
            index.lce(*args)
        except exception:
            pass
        else:
            raise AssertionError((args, exception))
    assert index.equivalent(0, 0, 0, 0, 3)
    try:
        index.equivalent(0, 0, 0, 0, 4)
    except IndexError:
        pass
    else:
        raise AssertionError("oversized slice accepted")
    return {"validation_cases": 7}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    rng = random.Random(20261203)
    started = time.perf_counter()
    results = {"seed": 20261203, "status": "passed"}
    for name, run in [
        ("suffix_array", check_suffix_arrays),
        ("rmq", lambda: check_rmq(rng)),
        ("frontiers", check_frontiers),
        ("finite_group_oracle", check_small_group_oracle),
        ("context_slices", lambda: check_context_slices(rng)),
        ("rational_slices", lambda: check_rationals(rng)),
        ("scaling", check_scaling),
        ("witnesses", lambda: check_witnesses(rng)),
        ("validation", check_validation),
    ]:
        results[name] = run()
        print(name + ": passed", flush=True)
    results["elapsed_seconds"] = round(time.perf_counter() - started, 3)
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(results, indent=2) + "\n")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
