"""Run with python3 verify.py. Emits a deterministic JSON verification record."""

import itertools
import json
import random
from collections import Counter

from hamming_oracle import SubstringHammingOracle


SEED = 20261203


def check_query(index, i, j, length, counts):
    expected = sum(
        index.first[i + offset] != index.second[j + offset]
        for offset in range(length)
    )
    actual = index.distance(i, j, length)
    if actual != expected:
        raise AssertionError((index.first, index.second, i, j, length, actual, expected))
    counts["distance_queries"] += 1
    counts["raw_characters_compared"] += length
    if not length:
        counts["empty_queries"] += 1
    elif i == 0 and j == 0 and length == index.n == index.m:
        counts["full_input_queries"] += 1
    if index.first == index.second and abs(i - j) < length:
        counts["same_input_overlapping_queries"] += 1


def check_prefixes(index, counts):
    """Exercise the signed-diagonal and implicit zero-padding conventions."""
    for delta in range(-index.n, index.m + 1):
        expected = 0
        expected_light = 0
        for x in range(index.n + 1):
            other = x + delta
            if 0 <= other <= index.m:
                actual = index._heavy_prefix(x, delta)
                if actual != expected:
                    raise AssertionError((index.first, index.second, x, delta, actual, expected))
                counts["heavy_prefix_checks"] += 1
                if index._light_prefix(x, delta) != expected_light:
                    raise AssertionError(("light-prefix", x, delta, expected_light))
                counts["light_prefix_checks"] += 1
                start = x // index.macro * index.macro
                end = start + (x - start) // index.stride * index.stride
                if end > start and end + delta < 0:
                    counts["negative_window_end_checks"] += 1
            if x < index.n and 0 <= other < index.m:
                if index.first[x] == index.second[other]:
                    if index.first[x] in index.slot:
                        expected += 1
                    else:
                        expected_light += 1


def check_select(index, i, j, length, counts):
    mismatches = [
        offset for offset in range(length)
        if index.first[i + offset] != index.second[j + offset]
    ]
    for rank, expected in enumerate([*mismatches, None], 1):
        actual = index.select_mismatch(i, j, length, rank)
        if actual != expected:
            raise AssertionError(("select", i, j, length, rank, expected, actual))
        counts["select_queries"] += 1


def exhaustive(counts):
    words = [
        word
        for size in range(5)
        for word in itertools.product((0, 1), repeat=size)
    ]
    for first in words:
        for second in words:
            for macro, stride in ((4, 2), (3, 1), (4, 4)):
                for heavy in (0, 1, None):
                    index = SubstringHammingOracle(first, second, macro, stride, heavy)
                    counts["exhaustive_indices"] += 1
                    for i in range(index.n + 1):
                        for j in range(index.m + 1):
                            limit = min(index.n - i, index.m - j)
                            for length in range(limit + 1):
                                check_query(index, i, j, length, counts)
                    check_prefixes(index, counts)
                    counts["direct_entry_calls"] += index.backend.calls


def randomized(counts):
    rng = random.Random(SEED)
    for trial in range(140):
        n, m = rng.randrange(1, 72), rng.randrange(1, 72)
        alphabet_size = rng.choice((1, 2, 4, 9, 24))
        # Geometrically different frequencies, plus symbols in T absent from S.
        first = [min(rng.randrange(alphabet_size), rng.randrange(alphabet_size)) for _ in range(n)]
        if trial % 5 == 0:
            second = list(first)
        else:
            second = [rng.randrange(alphabet_size + 2) for _ in range(m)]
        stride = rng.randint(1, 8)
        macro = stride * rng.randint(1, 5)
        heavy = rng.choice((0, 1, 2, alphabet_size // 2, None))
        index = SubstringHammingOracle(first, second, macro, stride, heavy)
        counts["random_indices"] += 1
        for _ in range(140):
            i, j = rng.randrange(index.n + 1), rng.randrange(index.m + 1)
            length = rng.randrange(1 + min(index.n - i, index.m - j))
            check_query(index, i, j, length, counts)
        check_query(index, 0, 0, min(index.n, index.m), counts)
        check_prefixes(index, counts)
        counts["direct_entry_calls"] += index.backend.calls


def edge_cases(counts):
    # No user symbol is reserved as the padding symbol.
    a = (None, "", 0, -1, None, 0, "", -1, 0, "", 0)
    b = (0, None, -1, "", None, 0, "", -1, "", None, 0)
    for heavy in (0, 1, 2, None):
        index = SubstringHammingOracle(a, b, 8, 2, heavy)
        for i in range(len(a) + 1):
            for j in range(len(b) + 1):
                for length in range(1 + min(len(a) - i, len(b) - j)):
                    check_query(index, i, j, length, counts)
        check_prefixes(index, counts)
        counts["direct_entry_calls"] += index.backend.calls
    index = SubstringHammingOracle("a", "a", 1, 1)
    for i, j, length in ((-1, 0, 1), (0, -1, 0), (0, 0, -1), (1, 0, 1), (0, 2, 0)):
        try:
            index.distance(i, j, length)
        except ValueError:
            counts["invalid_queries_rejected"] += 1
        else:
            raise AssertionError((i, j, length))
    for macro, stride, heavy in ((0, 1, None), (3, 0, None), (3, 2, None), (1, 1, -1)):
        try:
            SubstringHammingOracle("", "", macro, stride, heavy)
        except ValueError:
            counts["invalid_constructions_rejected"] += 1
        else:
            raise AssertionError((macro, stride, heavy))


def dense_builder_and_select(counts):
    rng = random.Random(SEED + 1)
    cases = [
        ("", "", 4, 1),
        ("abcdefgh", "", 2, 1),
        ("", "zyx", 3, 1),
        ("aaaaaaaaa", "aaaaaaaaa", 3, 1),
        ("aaaaabbbccaab", "bcaacccababaa", 6, 2),
        ("0123456789", "9876543210", 4, 2),
        ("abcdefgh", "b", 12, 4),
    ]
    for _ in range(35):
        stride = rng.randrange(1, 4)
        macro = stride * rng.randrange(1, 4)
        first = tuple(rng.randrange(4) for _ in range(rng.randrange(1, 20)))
        second = tuple(rng.randrange(6) for _ in range(rng.randrange(1, 20)))
        cases.append((first, second, macro, stride))
    for first, second, macro, stride in cases:
        for heavy in (0, 1, None):
            direct = SubstringHammingOracle(first, second, macro, stride, heavy)
            dense = SubstringHammingOracle(
                first, second, macro, stride, heavy, coarse_method="product"
            )
            if direct.coarse != dense.coarse:
                raise AssertionError(("dense-coarse", first, second, macro, heavy))
            counts["dense_builder_indices"] += 1
            counts["coarse_table_cells_compared"] += sum(len(row) for row in dense.coarse)
            for _ in range(40):
                i, j = rng.randrange(dense.n + 1), rng.randrange(dense.m + 1)
                length = rng.randrange(1 + min(dense.n - i, dense.m - j))
                check_query(dense, i, j, length, counts)
                check_select(dense, i, j, length, counts)
            check_select(dense, 0, 0, min(dense.n, dense.m), counts)
            counts["direct_entry_calls"] += dense.backend.calls
    try:
        SubstringHammingOracle("", "", 1, 1).select_mismatch(0, 0, 0, 0)
    except ValueError:
        counts["invalid_selects_rejected"] += 1
    else:
        raise AssertionError("zero mismatch rank accepted")


if __name__ == "__main__":
    counters = Counter()
    exhaustive(counters)
    randomized(counters)
    edge_cases(counters)
    dense_builder_and_select(counters)
    if counters["negative_window_end_checks"] == 0 or counters["direct_entry_calls"] == 0:
        raise AssertionError("expected boundary and backend cases were not exercised")
    print(json.dumps({
        "status": "passed",
        "random_seed": SEED,
        "backend": "explicit exact dot product",
        "exhaustive_binary_input_lengths": [0, 1, 2, 3, 4],
        "counts": dict(sorted(counters.items())),
    }, indent=2))
