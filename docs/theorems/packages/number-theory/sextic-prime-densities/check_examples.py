"""Check the two totally real sextic examples. Requires Python 3 and SymPy."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
import warnings

import sympy as sp
from sympy.utilities.exceptions import SymPyDeprecationWarning

x, y = sp.symbols("x y")
P = [x**6 - 26*x**4 + 20*x**3 + 112*x**2 - 80*x - 28,
     x**6 - 30*x**4 + 20*x**3 + 156*x**2 - 120*x - 100]
Q = [x**6 - 31*x**4 + 290*x**2 - 841,
     x**6 - 54*x**4 + 923*x**2 - 5041]


def cycle_type(perm):
    unseen = set(range(len(perm)))
    lengths = []
    while unseen:
        i = next(iter(unseen))
        length = 0
        while i in unseen:
            unseen.remove(i)
            i = perm[i]
            length += 1
        lengths.append(length)
    return tuple(sorted(lengths))


def pair_statistics(pairs):
    counts = Counter()
    for a, b in pairs:
        ta, tb = cycle_type(a), cycle_type(b)
        counts["order"] += 1
        counts["linear"] += ta.count(1) != tb.count(1)
        counts["types"] += ta != tb
    return tuple(Fraction(counts[k], counts["order"]) for k in ["linear", "types"])


def parity(pi):
    return sum(pi[i] > pi[j] for i in range(3) for j in range(i + 1, 3)) % 2


def cubic_actions():
    for pi, rho in product(permutations(range(3)), repeat=2):
        if parity(pi) == parity(rho):
            for sign in (0, 1):
                yield tuple(tuple(2*sigma[i] + (j ^ sign)
                                  for i in range(3) for j in (0, 1))
                            for sigma in (pi, rho))


def tetrahedral_actions():
    flips = [v for v in product(range(2), repeat=3) if sum(v) % 2 == 0]
    for shift in range(3):
        for u, v in product(flips, repeat=2):
            yield tuple(tuple(2*((i + shift) % 3) + (j ^ w[i])
                              for i in range(3) for j in (0, 1))
                        for w in (u, v))


def splitting_type(poly, prime):
    assert sp.discriminant(poly, x) % prime
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", SymPyDeprecationWarning)
        factors = sp.factor_list(poly, modulus=prime)[1]
    assert all(e == 1 for h, e in factors)
    return tuple(sorted(sp.degree(h, x) for h, e in factors))


def main():
    cubic = x**3 + x**2 - 2*x - 1
    assert sp.discriminant(cubic, x) == 49
    for b, expected in zip([10, 12], P):
        f = (x-y)**3-b*(x-y)+10
        assert sp.resultant(f, y**2-2, y).expand() == expected
        assert sp.Poly(x**3-b*x+10).is_irreducible
    for a, expected in zip([3, 4], Q):
        # For u=a-theta and Norm(u)=m, the conjugate pair products are m/u.
        m = cubic.subs(x, a)
        assert sp.isprime(m)
        transformed = sp.cancel(y**3 * cubic.subs(x, a-m/y))
        assert sp.expand(transformed.subs(y, x**2)/m) == expected
    for poly in P + Q:
        assert sp.Poly(poly).is_irreducible
        assert sp.Poly(poly).count_roots(-sp.oo, sp.oo) == 6
    assert pair_statistics(cubic_actions()) == (Fraction(1, 9), Fraction(2, 9))
    assert pair_statistics(tetrahedral_actions()) == (Fraction(1, 8), Fraction(1, 8))
    for name, polys, prime, expected in [
        ("cubic", P, 17, [(1,)*6, (3, 3)]),
        ("cubic", P, 29, [(6,), (2, 2, 2)]),
        ("tetrahedral", Q, 41, [(1,)*6, (1, 1, 2, 2)]),
        ("tetrahedral", Q, 43, [(1, 1, 2, 2), (1,)*6]),
    ]:
        actual = [splitting_type(f, prime) for f in polys]
        assert actual == expected
        print(f"{name:12} p={prime}: {actual}")
    print("Both polynomial constructions, 4 real-root counts, and all density checks passed.")


if __name__ == "__main__":
    main()
