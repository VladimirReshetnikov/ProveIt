#!/usr/bin/env python3
"""Small-instance checks for the parity amplification paper (standard library only).

Exact rational checks for all polynomial identities; high-precision Decimal
checks for the radical Hellinger inequalities. No imported asymptotic theorem
is tested by this program.
"""
from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from math import prod


def trace_law(word, p):
    q = 1-p
    result = defaultdict(F)
    for keep in product((0, 1), repeat=len(word)):
        w = ''.join(c for c, t in zip(word, keep) if t)
        result[w] += p**sum(keep)*q**(len(word)-sum(keep))
    assert sum(result.values()) == 1
    return dict(result)


def repeated(law, b):
    return {t: prod(law[w] for w in t) for t in product(law, repeat=b)}


def dec(x):
    return Decimal(x.numerator)/Decimal(x.denominator)


def verify(u, v, p, b, k):
    P, Q = (repeated(trace_law(w, p), b) for w in (u, v))
    alphabet = sorted(set(P) | set(Q))
    P = {y:P.get(y,F(0)) for y in alphabet}
    Q = {y:Q.get(y,F(0)) for y in alphabet}
    M = {y:(P[y]+Q[y])/2 for y in alphabet}
    h = {y:(P[y]-Q[y])/(P[y]+Q[y]) for y in alphabet}
    J = sum(M[y]*h[y]**2 for y in alphabet)
    TV = sum(abs(P[y]-Q[y]) for y in alphabet)/2
    O = sum(min(P[y],Q[y]) for y in alphabet)
    assert O <= 1-J <= 2*O
    assert sum(M[y]*h[y] for y in alphabet) == 0
    assert sum(P[y]*h[y] for y in alphabet) == J
    assert sum(Q[y]*h[y] for y in alphabet) == -J
    assert all(sum(R[y]*h[y]**2 for y in alphabet) <= 2*J for R in (P,Q))
    Z = list(product((0,1),repeat=k))
    groups = [[],[]]
    for z in Z:
        groups[sum(z)%2].append(z)
    total = [F(0),F(0)]
    tv_sum = F(0)
    H_sq = F(0)
    affinity = Decimal(0)
    arbitrary = {z:F(i+1,len(Z)*(len(Z)+1)//2) for i,z in enumerate(Z)}
    S = tuple(range(0,k,2))
    fourier = sum(w*(-1)**sum(z[i] for i in S) for z,w in arbitrary.items())
    expected_stat = F(0)
    for y in product(alphabet,repeat=k):
        base = prod(M[t] for t in y)
        H = prod(h[t] for t in y)
        H_sq += base*H**2
        cond = {z:prod((P,Q)[bit][t] for bit,t in zip(z,y)) for z in Z}
        r0,r1 = [sum(cond[z] for z in part)/len(part) for part in groups]
        assert r0 == base*(1+H) and r1 == base*(1-H)
        total[0] += r0
        total[1] += r1
        tv_sum += abs(r0-r1)/2
        affinity += dec(r0*r1).sqrt()
        pop_prob = sum(arbitrary[z]*cond[z] for z in Z)
        expected_stat += pop_prob*prod(h[y[i]] for i in S)/J**len(S)
    assert total == [1,1]
    assert H_sq == J**k
    assert tv_sum == TV**k
    assert expected_stat == fourier
    hell = 1-affinity
    A = sum(dec(P[t]*Q[t]).sqrt() for t in alphabet)
    tol = Decimal('1e-60')
    assert 1-A <= dec(J)+tol <= 2*(1-A)+2*tol
    assert A*A <= dec(1-J)+tol and dec(1-J) <= A+tol
    assert dec(J**k)/2-tol <= hell <= dec(J**k)+tol
    if (u,v)==('01','10'):
        assert J == 1-(1-p*p)**b
        assert tv_sum == J**k
        assert abs(hell-dec(J**k)) < tol
    print(f'{u}/{v} p={p} b={b} k={k}: J={J} TV={float(tv_sum):.9g} H2={float(hell):.9g} PASS')


def main():
    with localcontext() as ctx:
        ctx.prec=85
        for u,v,p,b,k in [
            ('01','10',F(1,2),1,3),
            ('01','10',F(1,2),2,3),
            ('01','10',F(2,3),3,2),
            ('001','010',F(1,2),1,3),
            ('001','010',F(2,3),2,2),
            ('0101','1010',F(1,3),1,2),
            ('0','1',F(3,4),2,3),
        ]:
            verify(u,v,p,b,k)
    print('7 cases passed. All density, TV, Fourier, and erasure identities checked exactly.')
    print('Hellinger/affinity inequalities checked with 85-digit Decimal arithmetic.')

if __name__ == '__main__':
    main()
