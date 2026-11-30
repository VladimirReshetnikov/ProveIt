"""Exact short-direction decisions over Q with arbitrary algebraic scalars.

Requires SymPy. An input supplies a rational metric, rational local gauges
and a homogeneous cone membership test. A primitive integral direction
with first nonzero entry positive represents each point exactly once.
"""
from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import gcd, isqrt, prod
from sympy import Matrix, isprime


def valuation(x, p):
    x = F(x)
    if not x:
        raise ValueError("use only nonzero entries in a minimum valuation")
    n, d = abs(x.numerator), x.denominator
    order = 0
    while n % p == 0:
        n //= p
        order += 1
    while d % p == 0:
        d //= p
        order -= 1
    return order


def min_val(items, p):
    return min(valuation(x, p) for x in items if x)


def scan(gram, gauges, budget, cap, cone):
    G = Matrix(gram)
    if not G.is_symmetric() or not G.is_positive_definite or G.rows == 0:
        raise ValueError("positive definite rational matrix required")
    n = G.rows
    if any(not isprime(p) or Matrix(A).shape != (n, n) for p,A in gauges.items()):
        raise ValueError("gauges must use prime keys and the metric's dimension")
    gauges = {p: Matrix(A) for p,A in gauges.items()}
    tcap = F(cap)*F(budget)**2
    if cap <= 0 or budget < 1:
        raise ValueError("positive cap and budget at least one required")
    lower_factor = prod(F(p)**(2*min_val(A.inv(),p)) for p,A in gauges.items())
    gi = G.inv()
    bounds = [tcap*F(gi[i,i])/lower_factor for i in range(n)]
    radii = [isqrt((x.numerator-1)//x.denominator) for x in bounds]
    passing = []
    for z in product(*(range(-r,r+1) for r in radii)):
        if next((v for v in z if v), 0) <= 0 or reduce(gcd,z,0) != 1:
            continue
        if not cone(z):
            continue
        col = Matrix(z)
        local_scale = prod(F(p)**(-min_val(A*col,p)) for p,A in gauges.items())
        price = F((col.T*G*col)[0])*local_scale**2
        if price < tcap:
            passing.append((z, price))
    return radii, passing


def replay():
    eye2 = [[1,0],[0,1]]
    gauge2 = {2: [[F(1,2),0],[0,1]]}
    for cap, expected in [(F(4,25), []), (F(1,5), [((0,1),F(1))])]:
        radii, points = scan(eye2, gauge2, F(5,2), cap, lambda z: True)
        assert points == expected
        print(f"all rational directions, budget=5/2, cap={cap}: radii={radii}, points={points}")
    # Coordinate ordering 12,13,14,23,24,34 for a genuine Pluecker cone.
    h = 6
    gram = Matrix.eye(h)*2
    gram[0,0] = gram[5,5] = 2
    gram[0,5] = gram[5,0] = F(-3,2)
    eq = lambda z: z[0]*z[5]-z[1]*z[4]+z[2]*z[3] == 0
    _, all_points = scan(gram, {}, 1, F(3,2), lambda z: True)
    _, wedges = scan(gram, {}, 1, F(3,2), eq)
    assert all_points == [((1,0,0,0,0,1),F(1))] and not wedges
    print(f"exterior square: ambient points={all_points}; decomposable points={wedges}")
    # Unequal rational gauges with local cancellation, checked by an independent
    # scan much larger than the computed coordinate radii.
    gauges = {2:[[1,F(1,2)],[0,1]], 3:[[1,0],[1,F(1,3)]]}
    radii, detected = scan([[2,1],[1,3]], gauges, 3, 3, lambda z: True)
    manual = []
    for a,b in product(range(-25,26), repeat=2):
        if (a,b) <= (0,0) or gcd(a,b) != 1:
            continue
        s2 = min_val([F(a)+F(b,2),b],2)
        s3 = min_val([a,F(a)+F(b,3)],3)
        value = (2*a*a+2*a*b+3*b*b)*F(2)**(-2*s2)*F(3)**(-2*s3)
        if value < 27:
            manual.append(((a,b),value))
    assert max(radii) <= 25 and detected == manual
    print(f"two exceptional primes: {len(detected)} passing directions in radii {radii}")


if __name__ == "__main__":
    replay()
