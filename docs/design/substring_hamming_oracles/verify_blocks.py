"""Compare the block-only oracle to direct counts. Run with Python 3."""

import itertools
import json
from dataclasses import dataclass
from random import Random

from block_hamming import BlockHammingOracle


@dataclass(frozen=True)
class Symbol:
    value: int

    def __hash__(self):
        return 1  # Distinct symbols deliberately collide in the intern table.


def verify():
    counts = dict(indexes=0, boundary_cells=0, substring_queries=0,
                  swapped_indexes=0, invalid_calls=0,
                  packed_boundary_comparisons=0, packed_query_comparisons=0)

    def check(s, t, width, heavy_count):
        oracle = BlockHammingOracle(s, t, width, heavy_count)
        packed = BlockHammingOracle(s, t, width, heavy_count, backend="packed")
        counts["indexes"] += 1
        counts["swapped_indexes"] += int(oracle.swapped)
        first, second = (t, s) if oracle.swapped else (s, t)
        n, m = len(first), len(second)
        for delta in range(-n, m + 1):
            for b, actual in enumerate(oracle.boundary[delta + n]):
                expected = sum(0 <= p + delta < m and first[p] == second[p + delta]
                               for p in range(b * oracle.width))
                assert actual == expected, (s, t, width, heavy_count, delta, b)
                assert packed.boundary[delta + n][b] == actual
                counts["boundary_cells"] += 1
                counts["packed_boundary_comparisons"] += 1
        for i in range(len(s) + 1):
            for j in range(len(t) + 1):
                expected = 0
                for length in range(min(len(s) - i, len(t) - j) + 1):
                    if length:
                        expected += s[i + length - 1] != t[j + length - 1]
                    assert oracle.distance(i, j, length) == expected
                    assert packed.distance(i, j, length) == expected
                    counts["substring_queries"] += 1
                    counts["packed_query_comparisons"] += 1

    words = [x for n in range(5) for x in itertools.product("01", repeat=n)]
    for s in words:
        for t in words:
            for width, heavy in ((1, 0), (2, 1), (3, 2), (5, 8)):
                check(s, t, width, heavy)

    rng = Random(20261203)
    for _ in range(80):
        n, m = rng.randrange(1, 18), rng.randrange(1, 18)
        s = tuple(Symbol(rng.randrange(7)) for _ in range(n))
        t = tuple(Symbol(rng.randrange(7)) for _ in range(m))
        check(s, t, rng.randrange(1, 9), rng.randrange(9))
    check((None, -1, ("a",), None), (None, ("a",), "", -1, None), 3, 1)
    # 16 offsets x 12 heavy symbols cross several machine-word boundaries.
    check(tuple(i % 12 for i in range(23)), tuple((3*i + i//4) % 12 for i in range(29)),
          16, 12)
    check(("a", "b"), ("b", "a", "b"), 10**8, 10**8)

    oracle = BlockHammingOracle("abcdef", "ab", 2, 1)
    for args in ((-1, 0, 0), (0, -1, 0), (0, 0, -1), (7, 0, 0),
                 (0, 3, 0), (0, 1, 2), (5, 0, 2)):
        try:
            oracle.distance(*args)
        except ValueError:
            counts["invalid_calls"] += 1
        else:
            raise AssertionError(args)
    for width, heavy in ((0, 1), (-1, 2), (1, -1)):
        try:
            BlockHammingOracle("", "", width, heavy)
        except ValueError:
            counts["invalid_calls"] += 1
        else:
            raise AssertionError((width, heavy))
    try:
        BlockHammingOracle("", "", 1, 1, backend="invalid")
    except ValueError:
        counts["invalid_calls"] += 1
    else:
        raise AssertionError("invalid backend accepted")
    return counts


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2, sort_keys=True))
