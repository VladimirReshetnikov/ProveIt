#!/usr/bin/env python3
"""Compare two independent enumerations with the closed formula, exactly.

The first enumeration uses the source's updateRow/updateCol representatives
(reduced modulo the local uniformizer after their intervening t and t⁻¹ cancel).
The second acts on projective points by actual elements of the finite subgroups.
GF(4) is represented in the basis 1,a with a²+a+1=0.
"""
from collections import Counter
from fractions import Fraction
from itertools import product


class Field:
    def __init__(self, q):
        self.q = q
        self.elements = range(q)

    def add(self, x, y):
        return x ^ y if self.q == 4 else (x + y) % self.q

    def neg(self, x):
        return x if self.q == 4 else -x % self.q

    def mul(self, x, y):
        if self.q != 4:
            return x * y % self.q
        z = (x if y & 1 else 0) ^ (x << 1 if y & 2 else 0)
        return z ^ 7 if z & 4 else z

    def dot(self, x, y):
        value = 0
        for a, b in zip(x, y):
            value = self.add(value, self.mul(a, b))
        return value

    def inv(self, x):
        return next(y for y in self.elements if self.mul(x, y) == 1)

    def line(self, vector):
        first = next(x for x in vector if x != 0)
        return tuple(self.mul(x, self.inv(first)) for x in vector)

    def invertible(self, rows):
        rows = [list(row) for row in rows]
        for j in range(len(rows)):
            pivot = next((i for i in range(j, len(rows)) if rows[i][j]), None)
            if pivot is None:
                return False
            rows[j], rows[pivot] = rows[pivot], rows[j]
            for i in range(j + 1, len(rows)):
                coeff = self.neg(self.mul(rows[i][j], self.inv(rows[j][j])))
                rows[i] = [self.add(x, self.mul(coeff, y)) for x, y in zip(rows[i], rows[j])]
        return True


def check(q, n):
    field = Field(q)
    tails = list(product(field.elements, repeat=n-1))
    vectors = product(field.elements, repeat=n)
    points = {field.line(v) for v in vectors if any(v)}
    origin = (1,) + (0,) * (n-1)
    d = q ** (n-1)
    assert len(points) == (q**n - 1) // (q - 1)

    # The product in the checked source reduces to B_xi^{-1} C_z. Its first column
    # is (1 - xi_tail * z_tail, z_tail) for the two normalized inputs.
    representatives = Counter()
    for xi in tails:
        for z in tails:
            head = field.add(1, field.neg(field.dot(xi, z)))
            representatives[field.line((head,) + z)] += 1

    # H has block shape (a,0;u,B). P has shape (a,f;0,B).
    # H acts first. Store its endpoint histogram before applying P.
    blocks = [b for b in product(tails, repeat=n-1) if field.invertible(b)]
    h_hits = Counter()
    for a in range(1, q):
        for u in tails:
            h_hits[field.line((a,) + u)] += len(blocks)
    h_size = sum(h_hits.values())
    p_hits = Counter()
    p_size = 0
    for block in blocks:
        for a in range(1, q):
            for f in tails:
                p_size += 1
                for (z, *tail), weight in h_hits.items():
                    head = field.add(field.mul(a, z), field.dot(f, tail))
                    bottom = tuple(field.dot(row, tail) for row in block)
                    p_hits[field.line((head,) + bottom)] += weight

    assert p_size == h_size
    assert set(h_hits) == {(1,) + u for u in tails}
    assert all(hits * d == h_size for hits in h_hits.values())
    for point in points:
        expected = Fraction(int(point == origin), q**n) + Fraction(q**n-1, q**n*len(points))
        assert Fraction(p_hits[point], p_size*h_size) == expected
        assert Fraction(representatives[point], d*d) == expected
    others = {representatives[x] for x in points if x != origin}
    print(f"GF({q}) rank={n} points={len(points)} degree={d} "
          f"|P|={p_size} diagonal={representatives[origin]} off_diagonal={sorted(others)}")


if __name__ == "__main__":
    for q, n in [(2,1), (3,1), (2,2), (2,3), (2,4), (3,2), (3,3), (4,2), (4,3), (5,2)]:
        check(q,n)
    print("All point coefficients agree for every listed group, in exact rational arithmetic.")
