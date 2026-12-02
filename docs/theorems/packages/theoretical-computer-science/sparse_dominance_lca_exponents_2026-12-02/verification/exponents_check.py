#!/usr/bin/env python3
"""Exact checks of the exponent calculations in the paper.

The only input is the catalogued rectangular exponent (Input C of the paper)

    omega(a,b,c) = x + y + max(0,(x+y)z - xy)^2 / (4xyz),   x >= y >= z > 0.

Checked here:
  (a) Lemma 2.1: omega(1,r,1) = 2 on (0,1/2], = 2 + (2r-1)^2/(4r) on [1/2,1],
      omega(1,1+s,1) = 2 + s + 1/(4(1+s)); monotonicity on grids.
  (b) Theorem 1.1: E(sigma) = min(9/4, min over r of max(omega(1,r,1), 2 sigma - r, 2))
      has the stated closed form.  Exact at rational points where the square
      root is rational; by exhaustive grid minimisation elsewhere.
  (c) Proposition 3.3: the dense-embedding lower bound and the gap table.
  (d) Theorem 1.2: the dominance exponent (13 - sqrt 7)/4, root of
      8 s^2 + 4 s - 3 = 0, and its comparison with (3 + omega)/2.
  (e) Theorem 1.3: min over r of max(1 - r + omega(1,r,1), 3 - r, 2 + r) = 5/2.
Pure Python (fractions and decimal), no dependencies.
"""
from decimal import Decimal, getcontext
from fractions import Fraction as Fr
from math import sqrt

getcontext().prec = 60


def omega(a, b, c):
    x, y, z = sorted((Fr(a), Fr(b), Fr(c)), reverse=True)
    e = max(Fr(0), (x + y) * z - x * y)
    return x + y + e * e / (4 * x * y * z)


def E_closed(sigma):
    """Closed form of Theorem 1.1 (float)."""
    if sigma <= 1.25:
        return 2.0
    if sigma >= 1.625:
        return 2.25
    return (6 * sigma + 1 - sqrt((2 * sigma - 1) ** 2 - 2)) / 4


def check_shapes():
    for i in range(1, 201):
        r = Fr(i, 200)
        want = Fr(2) if r <= Fr(1, 2) else 2 + (2 * r - 1) ** 2 / (4 * r)
        assert omega(1, r, 1) == want
        s = Fr(i, 200)
        assert omega(1, 1 + s, 1) == 2 + s + 1 / (4 * (1 + s))
    vals = [omega(1, Fr(i, 400), 1) for i in range(1, 401)]
    assert all(a <= b for a, b in zip(vals, vals[1:]))
    vals = [omega(1, 1 + Fr(i, 400), 1) for i in range(0, 401)]
    assert all(a < b for a, b in zip(vals, vals[1:]))
    assert omega(1, 1, 1) == Fr(9, 4) and omega(1, Fr(1, 2), 1) == 2
    print('(a) shapes of omega(1,r,1) and omega(1,1+s,1): OK')


def check_sparse():
    # exact points: 2 sigma - 1 = (u + 2/u)/2, sqrt((2 sigma-1)^2-2) = (u - 2/u)/2, r = u/4
    for u in [Fr(2), Fr(9, 4), Fr(5, 2), Fr(3), Fr(7, 2), Fr(15, 4), Fr(4)]:
        x = (u + 2 / u) / 2
        y = (u - 2 / u) / 2
        assert x * x - 2 == y * y
        sigma = (x + 1) / 2
        r = u / 4
        assert Fr(5, 4) <= sigma <= Fr(13, 8) and Fr(1, 2) <= r <= 1
        E = (6 * sigma + 1 - y) / 4
        assert E == 2 * sigma - r == omega(1, r, 1), (u, sigma, r, E)
        assert 8 * r * r + (4 - 8 * sigma) * r + 1 == 0
    assert (Fr(13, 8) * 6 + 1 - Fr(7, 4)) / 4 == Fr(9, 4)
    # grid minimisation of max(omega(1,r,1), 2 sigma - r, 2)
    grid = [Fr(i, 4000) for i in range(1, 4001)]
    om = [omega(1, r, 1) for r in grid]
    worst = 0.0
    for k in range(100, 201):
        sigma = Fr(k, 100)
        best = min(max(o, 2 * sigma - r, Fr(2)) for o, r in zip(om, grid))
        best = min(best, Fr(9, 4))            # r = 1: every index is heavy, no light part
        err = float(best) - E_closed(float(sigma))
        assert 0 <= err < 1e-3, (sigma, float(best), E_closed(float(sigma)))
        worst = max(worst, err)
    print(f'(b) closed form E(sigma) on [1,2]: exact at 7 rational points; '
          f'grid minimum within {worst:.1e} from above: OK')
    # comparison with the power law m^(2/3) n^(7/6) obtained by linear interpolation
    rows = []
    for sigma in (1.25, 1.3, 1.375, 1.4375, 1.5, 1.5625, 1.625):
        power = 2 * sigma / 3 + 7 / 6
        assert E_closed(sigma) <= power + 1e-12
        rows.append((sigma, power, E_closed(sigma)))
    return rows


def lower(sigma):
    return float(omega(1, Fr(sigma) - 1, 1)) if sigma > 1 else 2.0


def check_lower(rows):
    for k in range(101, 201):
        sigma = Fr(k, 100)
        L = float(omega(1, sigma - 1, 1))
        assert L <= E_closed(float(sigma)) + 1e-12
        if sigma <= Fr(3, 2):
            assert L == 2.0
    assert omega(1, 1, 1) == Fr(9, 4)
    print('(c) lower bound omega(1, sigma-1, 1) <= E(sigma), equal for sigma <= 5/4 and at sigma = 2: OK')
    print('      sigma   interpolated   exact E   lower bound')
    for sigma, power, E in rows + [(1.75, 2.25, 2.25), (2.0, 2.25, 2.25)]:
        print(f'      {sigma:<7} {min(power, 2.25):<14.4f} {E:<9.4f} {lower(Fr(sigma).limit_denominator(10000)):.4f}')


def check_dominance():
    s = (Decimal(7).sqrt() - 1) / 4
    assert abs(8 * s * s + 4 * s - 3) < Decimal(10) ** -50
    lhs = 2 + s + 1 / (4 * (1 + s))           # omega(1, 1+s, 1)
    assert abs(lhs - (3 - s)) < Decimal(10) ** -50
    expo = (13 - Decimal(7).sqrt()) / 4
    assert abs(expo - (3 - s)) < Decimal(10) ** -50
    # the crossing is the minimum of max(omega(1,1+s,1), 3 - s) over s in [0,1]
    best = min(max(float(omega(1, 1 + Fr(i, 4000), 1)), 3 - i / 4000) for i in range(0, 4001))
    assert 0 <= best - float(expo) < 1e-3
    assert float(expo) < float((3 + Fr(9, 4)) / 2)          # beats (3 + omega)/2 = 21/8
    print(f'(d) dominance exponent (13 - sqrt 7)/4 = {float(expo):.6f} < 21/8 = 2.625: OK')


def check_witness():
    best = None
    for i in range(1, 4001):
        r = Fr(i, 4000)
        v = max(1 - r + omega(1, r, 1), 3 - r, 2 + r)
        if best is None or v < best[0]:
            best = (v, r)
    assert best == (Fr(5, 2), Fr(1, 2))
    print('(e) minimum-witness exponent: min-max equals 5/2, attained at r = 1/2: OK')


if __name__ == '__main__':
    check_shapes()
    rows = check_sparse()
    check_lower(rows)
    check_dominance()
    check_witness()
    print('OK')
