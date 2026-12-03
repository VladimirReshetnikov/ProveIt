"""Check banded queries and stored boundaries against direct counting."""

from itertools import product
import json
import random

from banded_hamming import BandedHammingOracle


def run():
    totals = {"indexes": 0, "boundary_counts": 0, "valid_queries": 0,
              "cross_chunk_queries": 0, "invalid_queries": 0}
    rng = random.Random(314159)

    def check_case(s, t, width, macro, stride, heavy_count, coarse, exhaustive):
        index = BandedHammingOracle(s, t, width, macro, stride, heavy_count, coarse)
        n = len(s)
        totals["indexes"] += 1
        for chunk, counts in enumerate(index.boundary):
            end = min(chunk * width, n)
            for delta in range(-width, width + 1):
                expected = sum(s[i] == t[i + delta]
                               for i in range(end) if 0 <= i + delta < n)
                assert counts[width + delta] == expected
                totals["boundary_counts"] += 1
        if exhaustive:
            queries = ((i, j, length)
                       for i in range(n + 1)
                       for j in range(max(0, i - width), min(i + width, n) + 1)
                       for length in range(n - max(i, j) + 1))
        else:
            queries = [(0, 0, n), (n, n, 0), (0, width, n - width),
                       (width, 0, n - width)]
            for _ in range(120):
                i = rng.randrange(n + 1)
                j = rng.randint(max(0, i - width), min(n, i + width))
                length = rng.randint(0, n - max(i, j))
                queries.append((i, j, length))
        for i, j, length in queries:
            expected = sum(s[i + k] != t[j + k] for k in range(length))
            assert index.distance(i, j, length) == expected, (s, t, i, j, length)
            totals["valid_queries"] += 1
            if length > 0 and i // width != (i + length - 1) // width:
                totals["cross_chunk_queries"] += 1
        bad_queries = [(-1, 0, 0), (0, 0, -1), (0, 0, n + 1)]
        if width < n:
            bad_queries.extend([(0, width + 1, 0), (width + 1, 0, 0)])
        for args in bad_queries:
            try:
                index.distance(*args)
            except ValueError:
                totals["invalid_queries"] += 1
            else:
                raise AssertionError(("invalid query accepted", args))

    for n in range(1, 5):
        strings = list(product((0, 1), repeat=n))
        for s in strings:
            for t in strings:
                for width in range(1, n + 1):
                    check_case(s, t, width, 2, 1, 1, "scan", True)

    for n in (7, 11, 29):
        symbols = (None, -1, "x", 12, ("z",))
        s, t = (rng.choices(symbols, k=n) for _ in range(2))
        for width in (1, 3, n):
            for heavy_count in (0, 2, None):
                check_case(s, t, width, 4, 2, heavy_count, "product", False)
    return {"seed": 314159, "status": "passed", **totals}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
