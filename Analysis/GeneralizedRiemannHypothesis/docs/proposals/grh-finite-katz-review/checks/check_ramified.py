#!/usr/bin/env python3
"""Exact test at the ramified prime 7 in Q(sqrt(-7)), with v(7)=1."""
from fractions import Fraction as F
from math import comb, factorial
import json

from check_jets import valuation

P = 7
ZERO = F(0), F(0)
ONE = F(1), F(0)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def product(x, y):
    return x[0]*y[0] - P*x[1]*y[1], x[0]*y[1] + x[1]*y[0]


def order(x):
    # The two nonzero summands have valuations in disjoint cosets of Z.
    a, b = x
    candidates = []
    if a:
        candidates.append(F(valuation(a, P)))
    if b:
        candidates.append(valuation(b, P) + F(1, 2))
    return min(candidates)


def check(bound):
    # ell(u)/u = 1 + sum u^(p^j-1)/pi^j, with pi^2 = -7.
    terms = {}
    j, inv_power = 1, ONE
    while P**j <= bound:
        inv_power = product(inv_power, (F(0), F(-1, P)))
        terms[P**j-1] = inv_power
        j += 1
    powers = [{0: ONE}]
    while powers[-1]:
        next_power = {}
        for i, a in powers[-1].items():
            for j, b in terms.items():
                if i+j <= bound:
                    next_power[i+j] = add(next_power.get(i+j, ZERO), product(a,b))
        powers.append({i: v for i,v in next_power.items() if v != ZERO})

    rho = F(1,2*(P-1))
    gamma = F(1,P-1)-rho
    hits = misses = 0
    delta = [F(0)]
    for n in range(1,bound+1):
        coeffs = {}
        for j, poly in enumerate(powers):
            basis = (-1)**j * comb(n+j-1,j)
            for i, a in poly.items():
                if i<n:
                    coeffs[i] = add(coeffs.get(i,ZERO), product((basis,0),a))
        row = {n-i: order(product((factorial(n-1)*(n-i),0),a))
               for i,a in coeffs.items() if a != ZERO}
        delta.append(min(row.values()))
        assert delta[n] <= gamma*n
        t = 1+(n-1) % (P-1)
        N, ds = n, []
        while N:
            N, d = divmod(N,P)
            ds.append(d)
        assert delta[n] >= (n-sum(ds))*gamma
        # Here t < p, so every multinomial with sum t is a p-adic unit.
        expected = sum(ds)==t
        lower = valuation(F(factorial(n)),P) - (n-t)*rho
        assert delta[n] >= lower and (delta[n]==lower)==expected
        if expected:
            assert row[t]==lower
            hits += 1
        else:
            misses += 1
    pairs = [(m,n) for m in range(1,bound) for n in range(1,bound+1-m)]
    assert all(delta[m+n] >= delta[m]+delta[n] for m,n in pairs)
    return dict(field="Q(sqrt(-7))", prime=P, e=2, q=P, order_bound=bound,
                lower_envelope_hits=hits, lower_envelope_misses=misses,
                superadditive_pairs=len(pairs),
                endpoints={str(n):str(delta[n]) for n in (1,7,49)})


if __name__ == "__main__":
    print(json.dumps(check(84),indent=2))
