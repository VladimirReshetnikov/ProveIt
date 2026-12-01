"""Brute-force checks of the encoding lemma (Lemma 2.2) and of the
smooth/rough fibre argument (proof of Theorem 1.6) of the paper.

1. S is injective and S(gcd(a,b)) = S(a) & S(b) for all a,b <= A_MAX.
2. For every r-subset of {1..N}: equal pairwise gcd  <=>  the sets S(a_i)
   form an r-sunflower (r = 3, 4).
3. gcd(d*m1, d*m2) = d*gcd(m1, m2); and for the y-smooth/y-rough splitting
   n = d(n)*m(n): Omega(m(n)) <= log n / log y.
"""
import json
import sys
from itertools import combinations
from math import gcd, log

from common import S, big_omega, factor, is_gcd_sunflower, is_set_sunflower

A_MAX = 1500
res = {}

Sv = {n: S(n) for n in range(1, A_MAX + 1)}
assert len(set(Sv.values())) == A_MAX, "S not injective"
cnt = 0
for a in range(1, A_MAX + 1):
    for b in range(a, A_MAX + 1):
        assert Sv[gcd(a, b)] == Sv[a] & Sv[b]
        cnt += 1
assert all(len(Sv[n]) == big_omega(n) for n in Sv)
res["gcd_intersection_pairs_checked"] = cnt

for r, N in ((3, 110), (4, 44), (5, 26)):
    c = pos = 0
    for T in combinations(range(1, N + 1), r):
        a = is_gcd_sunflower(T)
        b = is_set_sunflower([Sv[t] for t in T])
        assert a == b, T
        c += 1
        pos += a
    res[f"sunflower_equivalence_r{r}_N{N}"] = {"subsets": c, "sunflowers": pos}

# fibre argument
c = 0
for y in (2, 3, 5, 7, 11):
    for n in range(1, 20001):
        f = factor(n)
        d = 1
        m = 1
        for p, e in f.items():
            if p <= y:
                d *= p ** e
            else:
                m *= p ** e
        assert d * m == n
        assert big_omega(m) <= log(n) / log(y) + 1e-12
        c += 1
for d in range(1, 60):
    for m1 in range(1, 60):
        for m2 in range(1, 60):
            assert gcd(d * m1, d * m2) == d * gcd(m1, m2)
res["fibre_checks"] = c
json.dump(res, sys.stdout, indent=1)
print()
