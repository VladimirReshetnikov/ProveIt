#!/usr/bin/env python3
"""Exact sparse checks of the homogeneous unitriangular basis over F_p."""
from itertools import product
import json


def raise_once(vector, n, p):
    raised = {}
    for a, coeff in vector.items():
        for i in range(n):
            b = a[:i] + ((a[i] + 1) % p,) + a[i+1:]
            raised[b] = (raised.get(b, 0) + coeff) % p
    return {b: c for b, c in raised.items() if c}


def check(n, p):
    # Always choose e=0. Check every b in its zero slice, including nonzero tails.
    pivots = set()
    chains = 0
    for tail in product(range(p), repeat=n-1):
        b = (0,) + tail
        v = {b: 1}
        for j in range(p):
            lead = (j,) + tail
            assert v.get(lead) == 1
            assert all(a == lead or a[0] < j for a in v)
            assert all((sum(a) - sum(b) - j) % p == 0 for a in v)
            assert lead not in pivots
            pivots.add(lead)
            v = raise_once(v, n, p)
        assert v == ({b: n % p} if n % p else {})
        chains += 1
    assert len(pivots) == p**n
    return dict(p=p, coordinates=n, coefficient_at_wrap=n % p,
                chains_checked=chains, homogeneous_pivots_checked=len(pivots))


if __name__ == '__main__':
    cases = [(2, 2), (3, 2), (3, 3), (2, 3), (5, 5), (2, 5)]
    print(json.dumps([check(n, p) for n, p in cases], indent=2))
