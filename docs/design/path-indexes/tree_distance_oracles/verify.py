"""Deterministic differential and accounting tests for tree_index.py.

Run with Python 3 from the directory containing both files.
"""

from itertools import product
from random import Random

from tree_index import TreeProductIndex


def distance_table(edges):
    """All-pairs distances by Floyd-Warshall, independent of centroid recursion."""
    size = len(edges) + 1
    infinity = 1 + sum(weight for _, _, weight in edges)
    result = [[infinity] * size for _ in range(size)]
    for vertex in range(size):
        result[vertex][vertex] = 0
    for left, right, weight in edges:
        result[left][right] = result[right][left] = weight
    for middle in range(size):
        for left in range(size):
            for right in range(size):
                via_middle = result[left][middle] + result[middle][right]
                result[left][right] = min(result[left][right], via_middle)
    return result


def check_instance(trees, left, right, limits, power=1):
    tables = [distance_table(edges) for edges in trees]
    expected = [
        [sum(table[u][v] ** power for table, u, v in zip(tables, a, b)) for b in right]
        for a in left
    ]
    m = len(left) + len(right)
    dimension = len(trees)
    count = 0
    comparisons = 0
    for limit in sorted(set(limits)):
        if power == 1:
            index = TreeProductIndex(trees, left, right, limit)
        else:
            index = TreeProductIndex(trees, left, right, limit, power=power)
        statistics = index.stats
        heavy = statistics["heavy_clusters"]
        events = statistics["correction_events"]
        width = statistics["width"]
        features_per_center = 2 if power == 1 else 2 * (power + 1)
        assert width == index.width == features_per_center * heavy, (width, heavy)
        for features in index.left_features + index.right_features:
            assert all(0 <= column < width for column in features)
        assert heavy * limit <= dimension * max(0, 2 * m - limit)
        if m <= limit:
            assert heavy == 0
        assert 4 * events <= dimension * m * limit
        assert 0 <= statistics["nonzero_corrections"] <= events
        counted_nonzeros = 0
        for i, row in enumerate(expected):
            for j, want in enumerate(row):
                coarse = index.coarse(i, j)
                repair = index.correction(i, j)
                if m <= limit:
                    assert repair >= 0
                else:
                    # A detour through the last shared center can only overestimate.
                    assert repair <= 0
                counted_nonzeros += int(repair != 0)
                got = index.query(i, j)
                assert got == want == coarse + repair == index.direct(i, j), (
                    trees, left, right, limit, i, j, want, got, coarse, repair
                )
                comparisons += 1
        assert counted_nonzeros == statistics["nonzero_corrections"]
        count += 1
    return count, comparisons


def random_tree(rng, size):
    edges = [(rng.randrange(vertex), vertex, rng.randrange(9)) for vertex in range(1, size)]
    rng.shuffle(edges)
    return [(u, v, w) if rng.randrange(2) else (v, u, w) for u, v, w in edges]


def instances():
    yield [[]], [(0,)] * 7, [(0,)] * 11, [1, 2, 6, 17, 18, 25]
    path = [(v, v + 1, v % 4) for v in range(16)]
    star = [(0, v, 10**23 + v if v % 3 else 0) for v in range(1, 10)]
    # Repeated occurrences can share a label with occurrences of either color.
    yield [path, star], [(0, 1), (8, 0)] * 7, [(16, 5), (8, 0), (3, 2)] * 4, range(1, 29)
    # A large component may have terminals on only one side of the catalog.
    yield [path], [(0,)] * 17 + [(1,)], [(16,)] * 9, [1, 3, 5, 8, 11, 27]
    # Long stretches of the input trees contain no terminals.
    yield [path, []], [(1, 0), (15, 0), (15, 0)], [(1, 0), (3, 0)], range(1, 7)
    yield [star], [], [(5,), (4,)], [1, 2, 3]
    yield [path], [(13,)], [], [1, 3]
    yield [[]], [], [], [1, 3]
    # Exhaust every labeled two-row catalog on each side over a three-node path.
    short = [(0, 1, 0), (1, 2, 7)]
    rows = list(product([(0,), (1,), (2,)], repeat=2))
    for left, right in product(rows, repeat=2):
        yield [short], left, right, range(1, 6)
    rng = Random(20261203)
    for _ in range(120):
        trees = [random_tree(rng, rng.randint(1, 16)) for _ in range(rng.randint(1, 5))]
        domain = [tuple(rng.randrange(len(tree) + 1) for tree in trees) for _ in range(12)]
        left = [rng.choice(domain) for _ in range(rng.randint(1, 16))]
        right = [rng.choice(domain) for _ in range(rng.randint(1, 13))]
        m = len(left) + len(right)
        yield trees, left, right, [1, 2, rng.randint(1, m), m - 1, m, m + 1]


def rank_mod_prime(matrix, prime=1009):
    """Small independent rank certificate over a prime field."""
    rows = [[x % prime for x in row] for row in matrix]
    rank = 0
    for column in range(len(rows[0])):
        pivot = next((r for r in range(rank, len(rows)) if rows[r][column]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inv = pow(rows[rank][column], -1, prime)
        for other in range(rank + 1, len(rows)):
            factor = rows[other][column] * inv % prime
            rows[other] = [(a - factor * b) % prime for a, b in zip(rows[other], rows[rank])]
        rank += 1
    return rank


def path_checks():
    for n in (2, 3, 5, 8, 15, 24):
        path = [(i, i + 1, 1) for i in range(n - 1)]
        points = [(i,) for i in range(n)]
        index = TreeProductIndex([path], points, points, 3)
        dense = [[index.query(i, j) for j in range(n)] for i in range(n)]
        coarse = [[index.coarse(i, j) for j in range(n)] for i in range(n)]
        assert rank_mod_prime(dense) == n
        assert rank_mod_prime(coarse) <= index.width
    return 6


def main():
    catalogs = indexes = entries = 0
    for trees, left, right, limits in instances():
        built, checked = check_instance(trees, left, right, limits)
        catalogs += 1
        indexes += built
        entries += checked
    powered_indexes = powered_entries = 0
    for trees, left, right, limits in instances():
        # Recompute every matrix independently at each degree.
        for power in (2, 3, 4):
            built, checked = check_instance(trees, left, right, limits, power)
            powered_indexes += built
            powered_entries += checked
    witnesses = path_checks()
    print(f"Verified {catalogs} catalog instances, {indexes} threshold settings, "
          f"{entries} queried entries, and {witnesses} path-rank checks.")
    print(f"Powered distances at p = 2, 3, 4: verified {powered_indexes} threshold/degree "
          f"settings and {powered_entries} queried entries.")


if __name__ == "__main__":
    main()
