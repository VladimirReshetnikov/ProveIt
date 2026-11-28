#!/usr/bin/env python3
"""Exact finite checks of the weighted-minor minimum outside the signed flag orbit."""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod
from random import Random
import json
from sympy import Matrix, eye, diag, I, simplify

def determinant(a):
    """Exact determinant by Gaussian elimination over the rationals, including the empty minor."""
    a = [row[:] for row in a]
    value = F(1)
    for j in range(len(a)):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return F(0)
        if j != pivot:
            a[j], a[pivot] = a[pivot], a[j]
            value = -value
        q = a[j][j]
        value *= q
        for i in range(j + 1, len(a)):
            c = a[i][j] / q
            for col in range(j + 1, len(a)):
                a[i][col] -= c * a[j][col]
    return value

def orthogonal(n, rng):
    # Products of rational orthogonal plane rotations, in both orientations.
    u = [[F(i == j) for j in range(n)] for i in range(n)]
    for _ in range(3*n):
        i,j = rng.sample(range(n),2)
        c,s = rng.choice([(F(3,5),F(4,5)),(F(-5,13),F(12,13)),(F(0),F(-1))])
        u[i], u[j] = ([c*x-s*y for x,y in zip(u[i],u[j])],
                      [s*x+c*y for x,y in zip(u[i],u[j])])
    return u

def normalized_flag_ratios(u, d):
    ratios, probabilities = [], []
    n = len(d)
    for k in range(1, n):
        plucker = {}
        for rows in combinations(range(n),k):
            plucker[rows] = determinant([u[i][:k] for i in rows])**2
        assert sum(plucker.values()) == 1
        gram = [[sum(d[a]*u[a][i]*u[a][j] for a in range(n))
                 for j in range(k)] for i in range(k)]
        ratio = determinant(gram)/prod(d[:k])
        assert ratio == sum(p*prod(d[i] for i in rows) for rows,p in plucker.items())/prod(d[:k])
        p = plucker[tuple(range(k))]
        assert ratio >= p + (1-p)*d[k]/d[k-1]
        ratios.append(ratio)
        probabilities.append(p)
    return ratios, probabilities

def signed_prefixes(u, signs):
    # Signed Gram-Schmidt criterion. Nonpositive normalized leading minor excludes the flag.
    n = len(u)
    h = [[sum(signs[a]*u[a][i]*u[a][j] for a in range(n))
          for j in range(n)] for i in range(n)]
    return [prod(signs[:k])*determinant([row[:k] for row in h[:k]])
            for k in range(1,n)]

def threshold(d, gaps, signs):
    return min(((1+d[k+1]/d[k])/2)**gaps[k]
               for k in range(len(gaps)) if signs[k] != signs[k+1])

def maximum_at_cut(R, delta):
    if delta == 1:
        return (2/(1+R))**2
    if delta == 2 and R > 3:
        return F(32,27)/((R-1)*(R+1)**2)
    return R**(-delta-1)

def test_random():
    rng = Random(4891)
    total = outside = 0
    for n in range(2,6):
        for _ in range(10):
            u = orthogonal(n,rng)
            d = list(map(F, sorted(rng.sample(range(1,30),n))))
            gaps = [rng.randint(1,4) for i in range(n-1)]
            ratios, p = normalized_flag_ratios(u,d)
            value = prod(r**g for r,g in zip(ratios,gaps))
            for signs in product([-1,1],repeat=n):
                total += 1
                prefixes = signed_prefixes(u,signs)
                if all(x > 0 for x in prefixes):
                    continue
                outside += 1
                cuts = [k for k in range(n-1) if signs[k] != signs[k+1]]
                assert min(p[k] for k in cuts) <= F(1,2)
                assert value >= threshold(d,gaps,signs)
                assert any(2*p[k]+abs(prefixes[k]) <= 1 for k in cuts)
                for deltas in (gaps, [g+2 for g in gaps]):
                    observed = prod(abs(t)**(delta-1)/b**(delta+1)
                                    for t,delta,b in zip(prefixes,deltas,ratios))
                    cap = max(maximum_at_cut(d[k+1]/d[k],deltas[k]) for k in cuts)
                    assert observed <= cap
    assert outside > 0
    return {"flags_and_sign_patterns":total,"outside_flags":outside,"full_integrand_bounds":2*outside}

def test_attainment():
    # A complex rational unitary with squared moduli exactly 1/2 eliminates radicals.
    H = Matrix([[(1+I)/2,(1-I)/2],[(1-I)/2,(1+I)/2]])
    assert (H.H*H).applyfunc(simplify) == eye(2)
    cases = 0
    for n in range(2,7):
        d = [F(i*i+1) for i in range(1,n+1)]
        gaps = [1+(i%3) for i in range(n-1)]
        for k in range(n-1):
            u = eye(n)
            u[k:k+2,k:k+2] = H
            a = (u.H*diag(*d)*u).applyfunc(simplify)
            ratios = [a[:t,:t].det()/prod(d[:t]) for t in range(1,n)]
            assert all(simplify(r - ((1+d[k+1]/d[k])/2 if t==k else 1))==0
                       for t,r in enumerate(ratios))
            for signs in product([-1,1],repeat=n):
                if signs[k] == signs[k+1]:
                    continue
                j = (u.H*diag(*signs)*u)[:k+1,:k+1]
                assert simplify(j.det()) == 0
                pred = ((1+d[k+1]/d[k])/2)**gaps[k]
                assert simplify(prod(r**g for r,g in zip(ratios,gaps)) - pred)==0
                if pred == threshold(d,gaps,signs):
                    cases += 1
    return {"minimizing_boundary_witnesses":cases}

if __name__ == "__main__":
    print(json.dumps({**test_random(),**test_attainment()},indent=2))
