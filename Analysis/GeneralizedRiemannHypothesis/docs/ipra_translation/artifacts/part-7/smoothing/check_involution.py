#!/usr/bin/env python3
"""Exact verification of the character fibers for the involution Euler factors."""
from math import gcd
from fractions import Fraction as F


def characters(q):
    units = {a for a in range(q) if gcd(a, q) == 1}
    h = len(units)
    rows = [{1: 0}]
    while set(rows[0]) != units:
        g = min(units.difference(rows[0]))
        orbit = [1]
        u = g
        while u not in rows[0]:
            orbit.append(u)
            u = u*g % q
        new = []
        for row in rows:
            for k in range(h):
                if (len(orbit)*k - row[u]) % h == 0:
                    new.append({a*v % q: (e+j*k) % h for a, e in row.items()
                                for j, v in enumerate(orbit)})
        rows = new
    assert len(rows) == h
    return rows


def check(q):
    rows = characters(q)
    h, units = len(rows), sorted(rows[0])
    cases = 0
    for a in units:
        if a*a % q != 1:
            continue
        for g in units:
            orbit, v = [1], g
            while v != 1:
                orbit.append(v)
                v = v*g % q
            r = len(orbit)
            signed = [0]*r
            for row in rows:
                assert (2*row[a]) % h == 0 and (r*row[g]) % h == 0
                signed[r*row[g]//h] += 1 if row[a] == 0 else -1
            if a not in orbit:
                target = [0]*r
            elif a == 1:
                target = [h//r]*r
            else:
                assert r % 2 == 0 and orbit[r//2] == a
                target = [(-1)**j*(h//r) for j in range(r)]
            assert signed == target
            cases += 1
    return cases


def ceil_log2(x):
    n = max(0, x.numerator.bit_length()-x.denominator.bit_length())
    return n + int(2**n < x)


def schedule(q, alpha, B):
    h = sum(gcd(a,q) == 1 for a in range(q))
    D = max(q, -(-2*alpha.denominator // alpha.numerator))
    K = 1 + max(ceil_log2(4*q/alpha), ceil_log2(F(q))+(h-1)*ceil_log2(F(D))
                +4*h*(-(-B.numerator//B.denominator)+2))
    # Store E=(K+1)*2^K compactly. Realistic B may have thousands of bits.
    return h,D,K


if __name__ == '__main__':
    n = sum(check(q) for q in range(2,41))
    print('Finite group/frequency profiles passed:', n, '(moduli 2 through 40)')
    print('Cap example with Q=12, alpha=1/256 and B=2 (h,D,K):',
          schedule(12, F(1,256), F(2)))
    q = 18480
    h = sum(gcd(j,q) == 1 for j in range(q))
    eta, v = F(1,4), 6
    lam = eta/9
    G = 4 + ceil_log2(F(v)) + 2*(v+v*v)
    shell = (1 + ceil_log2(432/eta) + 2*G) / lam
    J0 = -(-shell.numerator//shell.denominator)
    moment = 16*(1+1/(2*lam))**3 + 2*(1+2/lam)**3
    C0 = 2*h*(moment+1)/lam
    B0 = J0*2**J0 + 704*C0*q*q/(lam*lam)
    _, _, K = schedule(q, F(1,2048*q**4), B0)
    print('Source Q=18480, beta=3/4, H=4: h, G, J0, bit_length(K), bit_length(E)-K =',
          h, G, J0, K.bit_length(), (K+1).bit_length())
