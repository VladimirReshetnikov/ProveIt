"""Exact tree-Wasserstein distances for two fixed catalogs of integer histograms.

Run this file to check the adapter against minimum-cost matching of unit masses.
"""

from itertools import permutations
from random import Random

from tree_index import TreeProductIndex, _Tree


class TreeTransportIndex:
    """Index total transport cost between equal-mass histograms on one weighted tree.

    Vertices are numbered 0..len(edges). A histogram gives the nonnegative
    integer mass at every vertex, in vertex order. query(i, j) returns the
    unnormalized minimum transport cost. For a probability interpretation,
    divide by the common total mass when it is positive.
    """

    def __init__(self, edges, left, right, leaf_limit):
        tree = _Tree(edges)
        left = [tuple(row) for row in left]
        right = [tuple(row) for row in right]
        rows = left + right
        self.total_mass = sum(rows[0]) if rows else 0
        for row in rows:
            if len(row) != tree.order or any(not isinstance(v, int) or v < 0 for v in row):
                raise ValueError("each histogram needs one nonnegative integer per vertex")
            if sum(row) != self.total_mass:
                raise ValueError("all histograms must have equal total mass")

        parent = tree.ancestors[0]
        descending = sorted(range(1, tree.order), key=tree.depth.__getitem__, reverse=True)
        masses = []
        for row in rows:
            subtree = list(row)
            for vertex in descending:
                subtree[parent[vertex]] += subtree[vertex]
            masses.append(subtree)

        factors = []
        points = [[] for _ in rows]
        for vertex in range(1, tree.order):
            # Each edge contributes weight times the absolute mass discrepancy.
            weight = tree.root_distance[vertex] - tree.root_distance[parent[vertex]]
            values = sorted({row[vertex] for row in masses})
            labels = {value: i for i, value in enumerate(values)}
            path = [(i, i + 1, weight * (b - a))
                    for i, (a, b) in enumerate(zip(values, values[1:]))]
            factors.append(path)
            for point, row in zip(points, masses):
                point.append(labels[row[vertex]])
        self.index = TreeProductIndex(factors, points[:len(left)], points[len(left):], leaf_limit)

    def query(self, i, j):
        return self.index.query(i, j)


def independent_distances(edges):
    size = len(edges) + 1
    adjacency = [[] for _ in range(size)]
    for u, v, weight in edges:
        adjacency[u].append((v, weight))
        adjacency[v].append((u, weight))
    table = [[0] * size for _ in range(size)]
    for start in range(size):
        stack = [(start, -1, 0)]
        while stack:
            u, previous, distance = stack.pop()
            table[start][u] = distance
            stack.extend((v, u, distance + weight) for v, weight in adjacency[u] if v != previous)
    return table


def matching_cost(distance, a, b):
    """Minimum over all bijections between individual units of mass."""
    sources = [v for v, mass in enumerate(a) for _ in range(mass)]
    targets = [v for v, mass in enumerate(b) for _ in range(mass)]
    return min(sum(distance[x][y] for x, y in zip(sources, image)) for image in permutations(targets))


def check_catalog(edges, left, right):
    distance = independent_distances(edges)
    expected = [[matching_cost(distance, a, b) for b in right] for a in left]
    limits = {1, 3, len(left) + len(right)}
    for limit in sorted(limits):
        index = TreeTransportIndex(edges, left, right, limit)
        for i, row in enumerate(expected):
            for j, answer in enumerate(row):
                assert index.query(i, j) == answer, (edges, left[i], right[j], limit, answer)
    return len(limits), len(limits) * len(left) * len(right)


def main():
    rng = Random(20261203)
    branching = [(1, 0, 5), (1, 2, 0), (1, 3, 7)]
    catalogs = [
        ([], [[3], [3]], [[3]]),
        (branching, [[0] * 4] * 2, [[0] * 4] * 3),
        (branching, [[1, 0, 0, 2], [0, 3, 0, 0], [1, 0, 0, 2]],
         [[0, 0, 3, 0], [0, 1, 0, 2]]),
    ]
    for _ in range(15):
        size = rng.randrange(2, 8)
        mass = rng.randrange(6)
        edges = [(rng.randrange(i), i, rng.randrange(8)) for i in range(1, size)]
        def histogram():
            row = [0] * size
            for _ in range(mass):
                row[rng.randrange(size)] += 1
            return row
        catalogs.append((edges, [histogram() for _ in range(5)], [histogram() for _ in range(4)]))

    indexes = checks = 0
    for edges, left, right in catalogs:
        built, checked = check_catalog(edges, left, right)
        indexes += built
        checks += checked

    # Large numerical mass should create only two coordinate vertices.
    big = 10**25
    index = TreeTransportIndex([(0, 1, 9)], [[big, 0]], [[0, big]], 1)
    assert index.query(0, 0) == 9 * big
    assert index.index.trees[0].order == 2
    print(f"Verified {len(catalogs)} transport catalogs, {indexes} threshold settings, "
          f"and {checks} queries against exhaustive matching, plus a large-mass compression check.")


if __name__ == "__main__":
    main()
