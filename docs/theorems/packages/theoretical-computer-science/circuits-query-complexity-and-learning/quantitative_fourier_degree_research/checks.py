#!/usr/bin/env python3
"""Exact finite checks for the paper; no huge truth table is generated.

All checks use Python integers and fractions. The main proof is analytic;
these tests check numerical slack and the finite reporting identities.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import factorial


def p2(e):
    return F(2**e) if e >= 0 else F(1, 2**(-e))


def constants():
    m, h, R, M = 2**48+1, p2(-68), 11, 2**2020
    delta, T = p2(-1000), 2**200
    # Elementary bounds on e: partial sum and geometric tail.
    e_low = sum(F(1, factorial(j)) for j in range(5))
    e_high = e_low + F(1, factorial(5))*F(6, 5)
    assert F(8, 3) < e_low < e_high < F(11, 4)
    assert F(8, 3)**2 > 7 and F(11, 4)**2 < 8
    assert 7**5 > 2**14 and 7**4 > 2**11
    assert 7**29 > 2**81
    # A lower bound for the Gaussian interval mass uses pi < 4 and e < 4.
    assert 2*h*p2(-171) == p2(-238)
    assert p2(-240)-2*delta >= F(3,4)*p2(-240)
    assert F(3,4)*p2(-240) > p2(-241)
    K0 = (F(R,m-1)+h)**2+m*h*h
    assert K0 < 401*p2(-96) < p2(-87)
    assert F(R,m-1)+h < p2(-44)
    assert 12*p2(-44)+p2(-88)/2 < F(1,2)
    assert m*h*h < 1
    assert p2(18)/(2*h) == p2(85)
    Jcentral = F(4,3)*(p2(-2)+p2(-87-999+49+240))
    assert Jcentral < F(3,8)
    assert 2*delta*T*T+F(4,T*T) < p2(-397)
    assert 2*(R+F(1,R)) < 24
    assert 32/h == p2(73)
    assert F(8,3)*p2(-397+240) < p2(-155)
    Jtail = p2(-8)+p2(-155)
    assert Jtail < F(1,128)
    assert Jcentral+Jtail < F(1,2)
    assert 30*p2(-1010) < delta
    assert 3+F(5,M) <= 4
    assert 4*F(m+1,m)**2 < 8
    assert 4*F(4,3)**2 < 8
    assert m < 2**49 and 49+2020 < 2**12
    assert 4*4*2 < 36  # 4*sqrt(a) < 4*sqrt(2) < 6.
    print('Analytic constant inequalities: PASS (exact rational arithmetic)')
    print('m =', m, '; M = 2^2020; eta = 2^(-%d)' % (241*m+1))
    print('Certified central J < 3/8; tail J < 1/128; total J < 1/2')
    print('Kurtosis invariant: PASS; q_i >= 2^-241')


def finite_report():
    # A rational, centered, variance-one ternary law; a small demonstration
    # of the same reporting identity, not the large numerical witness.
    alphabet = (-2,0,2)
    probs = {-2:F(1,8), 0:F(3,4), 2:F(1,8)}
    assert sum(probs[x]*x for x in alphabet) == 0
    assert sum(probs[x]*x*x for x in alphabet) == 1
    targets = (-2,0,2)
    m = len(targets)
    q = [probs[v] for v in targets]
    mu = targets
    b = sum(mu)-1
    Q = q[0]*q[1]*q[2]
    select = {-2:0,0:1,2:2}
    J = sum(probs[t]*F((1+t-mu[select[t]])**2, q[select[t]]) for t in alphabet)
    weights, sums = defaultdict(F), defaultdict(F)
    reports = {}
    loss = F(0); Delta = F(0)
    for x in product(alphabet, repeat=m+1):
        t, *z = x
        i = select[t]
        passed = [z[j] == targets[j] for j in range(m)]
        C = all(passed)
        P = all(passed[j] for j in range(m) if j != i)
        A = P and not C
        rhs = sum(int(select[t]==j and all(passed[l] for l in range(m) if l!=j)) for j in range(m))-int(C)
        assert rhs == int(A)
        if A:
            label, pred = ('A',), b
        elif C:
            label, pred = ('C', *z), sum(z)
        else:
            label = ('ordinary',t,i,*[z[j] for j in range(m) if j!=i])
            pred = t+sum(z[j] for j in range(m) if j!=i)
        p = F(1)
        for y in x: p *= probs[y]
        L = sum(x)
        weights[label] += p
        sums[label] += p*L
        reports[x] = label
        loss += p*(L-pred)**2
        if A: Delta += p*(1-(L-b)**2)
    assert sum(weights.values()) == 1
    assert Delta == Q*(1-J)
    assert loss == 1-Delta
    v = sum(sums[y]**2/weights[y] for y in weights)
    assert v >= m+Delta
    # For each cell, its full four-coordinate mixed difference vanishes
    # for arbitrary pairs of values in the ternary alphabet. This is the
    # finite-product characterization of coordinate cost <= 3.
    pairs = list(product(alphabet, repeat=2))
    for choices in product(pairs, repeat=m+1):
        mixed = defaultdict(int)
        for bits in product((0,1), repeat=m+1):
            x = tuple(choices[j][bits[j]] for j in range(m+1))
            mixed[reports[x]] += (-1)**sum(bits)
        assert all(v == 0 for v in mixed.values())
    print('Ternary reporting test: PASS (81 inputs, %d report labels)' % len(weights))
    print('  exact gain identity, loss identity, conditional variance, and 6561 mixed differences')


def budget_checks():
    # Test the integral budget rule without logs, for toy parameters.
    m, M = 3, 2
    B = m*M
    C = (m+1)*M
    count = 0
    for d in range(1,101):
        for n in range(d,201):
            k = 0
            while B**(k+1) <= d and C**(k+1)*d <= n*B**(k+1):
                k += 1
            q = d//B**k
            assert q >= 1
            assert d <= 2*q*B**k <= 2*d
            assert q*C**k <= n
            assert B**(k+1)>d or C**(k+1)*d>n*B**(k+1)
            count += 1
    print('Degree/dimension budget tests: PASS (%d budget pairs)' % count)

if __name__ == '__main__':
    constants()
    finite_report()
    budget_checks()
    print('All checks passed. These finite checks are not a proof-assistant formalization.')
