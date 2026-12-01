"""Finite exact checks for The exponent of many-color Ramsey multiplicity.

Run with Python 3.10+. With --host FILE also count H_* homomorphisms in an
explicit simple graph. FILE is JSON {"vertices": N, "edges": [[i,j], ...]}.
That optional calculation enumerates N**13 assignments.
"""

import argparse
import json
from fractions import Fraction
from itertools import combinations, product
from math import prod

FACES = (
    (0, 1, 3), (0, 1, 9), (0, 2, 3), (0, 2, 9), (1, 3, 10),
    (1, 7, 10), (1, 7, 12), (1, 9, 12), (2, 3, 4), (2, 4, 9),
    (3, 4, 11), (3, 10, 11), (4, 8, 9), (4, 8, 11), (5, 6, 7),
    (5, 6, 11), (5, 7, 10), (5, 10, 11), (6, 7, 12), (6, 8, 11),
    (6, 8, 12), (8, 9, 12),
)


def witness_values(n, edges):
    """Evaluate the incidence pattern by summing out its 22 face labels."""
    if not isinstance(n, int) or n <= 0:
        raise ValueError("vertices must be a positive integer")
    neighbors = [0] * n
    for i, j in edges:
        if not 0 <= i < n or not 0 <= j < n or i == j:
            raise ValueError("invalid edge")
        if neighbors[i] & (1 << j):
            raise ValueError("repeated edge")
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i
    common = {(i, j, k): (neighbors[i] & neighbors[j] & neighbors[k]).bit_count()
              for i, j, k in product(range(n), repeat=3)}
    count = sum(prod(common[labels[a], labels[b], labels[c]] for a, b, c in FACES)
                for labels in product(range(n), repeat=13))
    return Fraction(sum(mask.bit_count() for mask in neighbors), n**2), Fraction(count, n**35)


def triforce_example():
    # Three parts of size 3. Each shadow triangle is one of the six triples.
    triples = {tuple(sorted((i, 3 + (i + a) % 3, 6 + (i + 2 * a) % 3)))
               for i in range(3) for a in range(2)}
    shadow = {pair for edge in triples for pair in combinations(edge, 2)}
    assert len(shadow) == 18
    assert {t for t in combinations(range(9), 3)
            if all(pair in shadow for pair in combinations(t, 2))} == triples
    adjacent = set()
    from itertools import permutations
    for edge in triples:
        adjacent.update(permutations(edge))
    count = sum((a, b, z) in adjacent and (a, y, c) in adjacent and (x, b, c) in adjacent
                for a, b, c, x, y, z in product(range(9), repeat=6))
    p = Fraction(len(adjacent), 9**3)
    t = Fraction(count, 9**6)
    assert (p, t, t / p**3) == (Fraction(4, 81), Fraction(4, 59049), Fraction(9, 16))
    print(f"Nine-vertex triforce witness: p={p}, t={t}, t/p^3={t / p**3}")


def color_example():
    # K2 as the base kernel, three colors, one tensor coordinate.
    q = 3
    labels = list(product(range(2), repeat=q))
    normalized, raw = {}, {}
    for a, b in product(labels, repeat=2):
        raw[a, b] = tuple(int(x != y) for x, y in zip(a, b))
        s = sum(raw[a, b])
        normalized[a, b] = tuple(Fraction(w, s) if s else Fraction(1, q) for w in raw[a, b])
        assert sum(normalized[a, b]) == 1
    assert all(sum(v[i] for v in normalized.values()) / len(normalized) == Fraction(1, q)
               for i in range(q))
    cycle = ((0, 1), (1, 2), (2, 3), (3, 0))
    for colors in ((0, 0, 0, 0), (0, 1, 0, 1), (0, 1, 2, 1)):
        def moment(table, i_colors):
            total = sum(prod(table[t[a], t[b]][color] for (a, b), color in zip(cycle, i_colors))
                        for t in product(labels, repeat=4))
            return Fraction(total, len(labels)**4)
        independent_product = Fraction(1)
        for i in set(colors):
            edges = [edge for edge, color in zip(cycle, colors) if color == i]
            good = sum(all(x[a] != x[b] for a, b in edges) for x in product(range(2), repeat=4))
            independent_product *= Fraction(good, 2**4)
        assert moment(raw, colors) == independent_product
        density = moment(normalized, colors)
        assert density == moment(normalized, tuple((i + 1) % q for i in colors))
        print(f"Three-color C4 {colors}: raw={independent_product}, normalized={density}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", help="optional JSON graph for the 35-vertex pattern")
    args = parser.parse_args()
    assert len(set(FACES)) == 22 and {p for face in FACES for p in face} == set(range(13))
    assert witness_values(2, [(0, 1)]) == (Fraction(1, 2), Fraction(2, 2**35))
    triforce_example()
    color_example()
    if args.host:
        with open(args.host, encoding="utf-8") as handle:
            graph = json.load(handle)
        p, h = witness_values(graph["vertices"], graph["edges"])
        print(f"H_* host: p={p}, t={h}, strict Sidorenko violation={h < p**66}")
