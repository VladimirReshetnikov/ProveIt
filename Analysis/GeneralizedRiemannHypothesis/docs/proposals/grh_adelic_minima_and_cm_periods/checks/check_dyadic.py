#!/usr/bin/env python3
"""Exact tests of the common scale and congruence injection, using fractions."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import prod
from collections import Counter


def ceil_log4(x):
    """Smallest integer e with 4**e >= x, for a positive fraction x."""
    p = F(1)
    e = 0
    while p < x:
        p *= 4
        e += 1
    while p / 4 >= x:
        p /= 4
        e -= 1
    return e


def choose_phase(squares):
    """All rounding costs use squares of lengths, so no logarithms are evaluated."""
    rows = []
    for s in squares:
        fac = prod(F(4)**ceil_log4(s / t) * t / s for t in squares)
        rows.append(fac)
    # Every off-diagonal pair contributes at most 4 to the product over all rows.
    n = len(squares)
    assert prod(rows) <= 4**(n * (n-1) // 2)
    idx = min(range(n), key=lambda i: rows[i])
    assert rows[idx] <= 2**(n-1)
    return squares[idx]


def phase_tests():
    data = tuple(map(F, [1, 2, 3, 4, 5, 8, 9, 16, 25, 32, 49, 64]))
    count = 0
    for n in range(1, 6):
        for squares in combinations_with_replacement(data, n):
            choose_phase(squares)
            count += 1
    return count


def points_in_disc(radius_sq, centre):
    """Integer points (a,b) in a strict complex disc with rational centre and squared radius."""
    lo = 1
    while lo * lo < 2 * max(abs(centre[0]), abs(centre[1]), F(1))**2 + 2 * radius_sq:
        lo += 1
    # |coordinate| ≤ |centre-coordinate| + sqrt(radius_sq).
    lo += 2
    return [(a,b) for a,b in product(range(-lo, lo+1), repeat=2)
            if (a-centre[0])**2 + (b-centre[1])**2 < radius_sq]


def translated_gaussian_tests():
    checked = Counter()
    centres = [(F(0),F(0)), (F(1,2),F(-2,5)), (F(-3,7),F(2,3))]
    for widths in [(1,1), (1,2), (2,3), (2,5), (3,7)]:
        for shear in [F(0), F(1,3), F(1,2)]:
            # z(u,v)=(w1*(u+shear*v),w2*v) over Gaussian integers. The shortest
            # vector on v=0 has length w1. The shortest off this line occurs
            # at a Gaussian unit v. Nonunits cost at least sqrt(2)*w2.
            squares = [F(widths[0]**2), F(widths[1]**2)+(shear*widths[0])**2]
            pivot = choose_phase(squares)
            for scale in [1, 4, 16]:
                A2 = pivot
                while A2 < max(squares) * scale:
                    A2 *= 4
                radiussq = A2 / 8  # n=2, f=1, A²=4fn r²
                e = [ceil_log4(A2/s) for s in squares]
                for cx, cy in product(centres, repeat=2):
                    yy = points_in_disc(radiussq/widths[1]**2, cy)
                    codes = set()
                    for c,d in yy:
                        shifted = (cx[0]-shear*c,cx[1]-shear*d)
                        xx = points_in_disc(radiussq/widths[0]**2, shifted)
                        for a,b in xx:
                            code = tuple(t % (2**ei) for t,ei in
                                         zip((a,b,c,d), (e[0],)*2+(e[1],)*2))
                            assert code not in codes
                            codes.add(code)
                    assert len(codes) <= 2**(2*sum(e))
                    checked['sets'] += 1
                    checked['points'] += len(codes)
    return checked


if __name__ == '__main__':
    print(f'Exact phase multisets: {phase_tests()}')
    stats = translated_gaussian_tests()
    print(f"Gaussian translated boxes: {stats['sets']}; point codes: {stats['points']}")
