#!/usr/bin/env python3
"""Exact phase/radius checks for finding a large symmetric marginal.

Depends only on the sibling verify_optics.py and the Python standard library.
The cyclotomic calculation represents every individual phase probe over
Q(i,sqrt(q),zeta_M), with M = 2t+1. It uses actual squared radii j/(t-k+1).
The harmless scaling alpha^(2t) is analytically canceled from each probe.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations
from math import comb

from verify_optics import (Gaussian, ONE, ZERO, antisymmetric, tensor,
                           weight_numerator)


@lru_cache(maxsize=None)
def cyclotomic(m):
    poly = [-1]+[0]*(m-1)+[1]
    for d in range(1, m):
        if m % d:
            continue
        factor = cyclotomic(d)
        quotient = [0]*(len(poly)-len(factor)+1)
        for j in range(len(quotient)-1, -1, -1):
            coeff = poly[j+len(factor)-1]
            quotient[j] = coeff
            for i, x in enumerate(factor):
                poly[i+j] -= x*coeff
        assert not any(poly)
        poly = quotient
    return tuple(poly)


def reduce_phase(poly, m):
    """Reduce modulo Phi_m, requiring only addition and integer products."""
    poly = poly.copy()
    phi = cyclotomic(m)
    for j in range(len(poly)-len(phi), -1, -1):
        coeff = poly[j+len(phi)-1]
        for i, f in enumerate(phi):
            poly[i+j] += (-f)*coeff
    return poly[:len(phi)-1]


def path_coefficients(state, n, chosen):
    """Compute [z^a bar(z)^b] by direct internal-output amplitude propagation."""
    chosen = tuple(chosen)
    t = len(chosen)
    out = {}
    for internal, amplitude in state.items():
        for dest in permutations(chosen):
            new = list(internal)
            fixed = 0
            for src, dst in zip(chosen, dest):
                new[dst] = internal[src]
                fixed += int(src == dst)
            # Each nonfixed mapping contributes z and each fixed mapping 1+z.
            bucket = out.setdefault(tuple(new), [ZERO]*(t+1))
            for j in range(fixed+1):
                bucket[t-fixed+j] += comb(fixed, j)*amplitude
    return {(a, b): sum((u[a]*u[b].conj() for u in out.values()), ZERO)
            for a in range(t+1) for b in range(t+1)}


def fourier_probe(coeffs, t, k, q):
    """Evaluate all 2t+1 phases, Fourier-filter, and divide by r^k."""
    m = 2*t+1
    total = [[ZERO]*m for _ in range(2)]
    for probe in range(m):
        val = [[ZERO]*m for _ in range(2)]
        for (a, b), v in coeffs.items():
            parity = (a+b) % 2
            phase = (probe*(a-b)) % m
            val[parity][phase] += v * Gaussian(q**((a+b)//2))
        # Multiply this measured value by the positive-frequency filter.
        for parity in range(2):
            for old, c in enumerate(val[parity]):
                total[parity][(old+k*probe) % m] += c
    red = [reduce_phase(poly, m) for poly in total]
    assert all(x == ZERO for x in red[1-k%2])
    assert all(x == ZERO for x in red[k%2][1:])
    return red[k%2][0] * Gaussian(1/(m*q**(k//2)))


def recover(coeffs, t, k):
    l = t-k+1
    values = [fourier_probe(coeffs, t, k, Fraction(j, l)) for j in range(1, l+1)]
    answer = sum(((-1)**(j-1)*comb(l, j)*v for j, v in enumerate(values, 1)), ZERO)
    assert answer.im == 0 and answer.re >= 0
    return answer.re


def check_state(state, n):
    probes = deletions = 0
    allslots = tuple(range(n))
    cached = {}
    for t in range(1, n+1):
        for chosen in combinations(allslots, t):
            coeffs = path_coefficients(state, n, chosen)
            for k in range(1, t+1):
                exact = sum(weight_numerator(state, n, s) for s in combinations(chosen, k))
                assert coeffs[0, k] == Gaussian(exact)
                obtained = recover(coeffs, t, k)
                assert obtained == exact
                cached[chosen, k] = obtained
                probes += (2*t+1)*(t-k+1)
    for k in range(1, n+1):
        chosen = allslots
        original = Fraction(cached[chosen, k], comb(n, k))
        while len(chosen) > k:
            children = [tuple(x for x in chosen if x != i) for i in chosen]
            ranked = [(Fraction(cached[ch, k], comb(len(ch), k)), ch) for ch in children]
            parent = Fraction(cached[chosen, k], comb(len(chosen), k))
            assert sum(score for score, _ in ranked)/len(chosen) == parent
            chosen = max(ranked)[1]
            deletions += 1
        assert cached[chosen, k] >= original
    return probes, deletions


def main():
    entangled = {(0, 0, 1): Gaussian(1, 2), (0, 1, 0): Gaussian(-1, 1),
                 (1, 0, 0): Gaussian(3), (1, 1, 0): Gaussian(2, -1)}
    states = [(entangled, 3), (tensor(antisymmetric(2), antisymmetric(2)), 4)]
    results = [check_state(*item) for item in states]
    print(f"{sum(p for p, _ in results)} exact physical phase probes, including primitive "
          "ninth roots, agree with direct projector sums.")
    print(f"{sum(d for _, d in results)} greedy deletions and all child-average identities pass.")


if __name__ == "__main__":
    main()
