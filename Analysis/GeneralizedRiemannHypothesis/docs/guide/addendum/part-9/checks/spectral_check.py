"""Exact checks of the stationary frame and a finite double-coset measure."""
from fractions import Fraction
from itertools import permutations
from math import comb, factorial, prod


def stationary_frame(depth):
    size = 2 * depth + 2
    nodes = [-(size + i) for i in range(size)]
    assert all(-3 * size <= x <= -size for x in nodes)
    a = 2
    pa = prod(a - x for x in nodes)
    # pair() operates on numerators [F], so the square roots cancel exactly.
    def pair(f, g):
        return -sum(Fraction(f(x) * g(x),
                             (x - a) * prod(x - y for y in nodes if x != y))
                    for x in nodes)

    monomials = [lambda x, j=j: x ** j * (x - a) for j in range(depth + 1)]
    one = lambda x: 1
    for i, f in enumerate(monomials):
        for j, g in enumerate(monomials):
            assert pair(f, g) == -(i == j == depth)
        assert pair(one, f) == 0
    assert pa * pair(one, one) == 1
    assert pa * pair(one, lambda x: x) == a


def double_coset():
    group = set(permutations(range(3)))
    identity = (0, 1, 2)
    s_group = {identity, (1, 0, 2)}
    level = {identity, (1, 0, 2)}

    def mul(g, h):
        return tuple(g[h[i]] for i in range(3))

    def inv(g):
        return tuple(g.index(i) for i in range(3))

    for t in group:
        stab = s_group & {mul(mul(t, k), inv(t)) for k in level}
        support = {mul(mul(s, t), k) for s in s_group for k in level}
        assert Fraction(len(support), len(s_group)) == Fraction(len(level), len(stab))
    # A constant restriction cannot descend with the sign on the common stabilizer.
    nontrivial = (1, 0, 2)
    assert mul(nontrivial, identity) == mul(identity, nontrivial)
    values_at = {}
    for s in s_group:
        for k in level:
            values_at.setdefault(mul(s, k), set()).add(1 if k == identity else -1)
    assert values_at[nontrivial] == {1, -1}


if __name__ == "__main__":
    for depth in range(7):
        stationary_frame(depth)
    double_coset()
    for h in range(16):
        assert factorial(2 * h) == comb(2 * h, h) * factorial(h) ** 2
    print("7 exact stationary-frame Gram and compression checks passed.")
    print("6 finite double-coset measure checks and stabilizer example passed.")
    print("16 determinant-power factorial comparisons passed.")
