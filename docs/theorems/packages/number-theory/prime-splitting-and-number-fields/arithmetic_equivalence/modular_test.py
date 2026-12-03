#!/usr/bin/env python3
"""Illustrative prime-only arithmetic equivalence test.

Input: monic separable integral polynomials (descending coefficient order).
For a positive equality certificate assume every factor field is totally real
or CM, and the adopted AxiomMath ERH result. A differing good prime certifies
inequality without this assumption. Capped scans are explicitly inconclusive.
Requires SymPy only for exact discriminants and input validation.
"""
import argparse
import math
from fractions import Fraction
from itertools import combinations
import sympy as sp

T = sp.Symbol('T')


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def rem(a, b, p):
    a = trim(a[:])
    if not b:
        raise ZeroDivisionError('zero polynomial')
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b):
        shift = len(a) - len(b)
        c = a[-1] * inv % p
        for i, bi in enumerate(b):
            a[i + shift] = (a[i + shift] - c * bi) % p
        trim(a)
    return a


def mulmod(a, b, f, p):
    if not a or not b:
        return []
    c = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            c[i+j] = (c[i+j] + ai*bj) % p
    return rem(c, f, p)


def gcd_degree(a, b, p):
    while b:
        a, b = b, rem(a, b, p)
    return len(a) - 1


def root_count(coeffs, p):
    """deg gcd(f, T^p-T), also valid for nonseparable reduction."""
    f = trim([int(a) % p for a in reversed(coeffs)])
    base = rem([0, 1], f, p)
    power = [1]
    e = p
    while e:
        if e & 1:
            power = mulmod(power, base, f, p)
        e >>= 1
        if e:
            base = mulmod(base, base, f, p)
    power += [0] * max(0, 2-len(power))
    power[1] = (power[1] - 1) % p
    return gcd_degree(f, rem(trim(power), f, p), p)


def primes_up_to(n):
    """Segmented sieve: memory O(sqrt(n)+block), inclusive upper limit."""
    if n < 2:
        return
    s = math.isqrt(n)
    small = bytearray(b'\x01') * (s+1)
    small[:2] = b'\x00' * min(2, len(small))
    for p in range(2, math.isqrt(s)+1):
        if small[p]:
            small[p*p:s+1:p] = b'\x00' * ((s-p*p)//p+1)
    base = [i for i in range(2, s+1) if small[i]]
    block = 32768
    for lo in range(2, n+1, block):
        hi = min(n+1, lo+block)
        a = bytearray(b'\x01') * (hi-lo)
        for p in base:
            if p*p >= hi:
                break
            k = max(p*p, ((lo+p-1)//p)*p)
            if k < hi:
                a[k-lo:hi-lo:p] = b'\x00' * ((hi-1-k)//p+1)
        yield from (lo+i for i, v in enumerate(a) if v)


def validate(coeffs):
    if len(coeffs) < 2 or coeffs[0] != 1:
        raise ValueError('nonconstant monic polynomials required')
    f = sp.Poly.from_list(coeffs, gens=T, domain=sp.ZZ)
    d = abs(int(f.discriminant()))
    if not d:
        raise ValueError('polynomial is not separable')
    return d


def cutoff(f, g):
    R = validate(f)*validate(g)
    n, m = len(f)-1, len(g)-1
    B = (n+m)**2+2*(n+m)*R.bit_length()
    return R, (100*B)**2


def compare(f, g, limit=None):
    R, bound = cutoff(f, g)
    end = bound if limit is None else min(bound, limit)
    tested = 0
    for p in primes_up_to(end):
        if R % p == 0:
            continue
        tested += 1
        a, b = root_count(f, p), root_count(g, p)
        if a != b:
            return dict(status='inequivalent', witness=p, counts=(a,b),
                        tested=tested, cutoff=bound, scanned_to=p)
    return dict(status='equivalent under admissibility and adopted ERH' if end == bound
                else 'inconclusive (capped scan)', tested=tested, cutoff=bound,
                scanned_to=end)


def moment(f, g, x):
    """Float diagnostic only; not a certified rounding implementation."""
    R = validate(f)*validate(g)
    val = math.fsum(root_count(f,p)*root_count(g,p)*math.log(p)*(1-p/x)
                    for p in primes_up_to(x) if R%p)
    return 2*val/x


def test():
    f, g, h = [1,0,-2], [1,0,-8], [1,0,-3]
    assert list(primes_up_to(20)) == [2,3,5,7,11,13,17,19]
    import random
    rng = random.Random(20261201)
    cases = 0
    for p in primes_up_to(97):
        for n in range(1,7):
            for _ in range(8):
                a = [1] + [rng.randrange(-20,21) for _ in range(n)]
                direct = sum(sum(c*pow(t,n-i,p) for i,c in enumerate(a))%p==0
                             for t in range(p))
                assert root_count(a,p)==direct, (a,p)
                cases += 1
    print('Modular gcd cross-checks:', cases, 'passed')
    print('Q(sqrt(2)) vs Q(sqrt(3)):', compare(f,h,1000))
    print('Two presentations of Q(sqrt(2)):', compare(f,g,1000))
    for x in [100,1000,10000,100000]:
        vals = [moment(a,b,x) for a,b in [(f,f),(f,g),(f,h)]]
        print('x =',x,' moments (expected 2,2,1):', [round(v,6) for v in vals])
    assert compare(f,h,1000)['status']=='inequivalent'
    assert compare(f,g,1000)['status'].startswith('inconclusive')
    # Finite group example for sharpness of the known qualitative bound.
    for q in [2,3,5,7,11,13]:
        diffs, squares, size = 0,0,0
        for a in range(1,q):
            for u in range(q):
                for v in range(q):
                    fu=sum((a*t+u)%q==t for t in range(q))
                    fv=sum((a*t+v)%q==t for t in range(q))
                    diffs += (fu!=fv)
                    squares += (fu-fv)**2
                    size += 1
        assert Fraction(diffs,size)==Fraction(2,q*q)
        assert Fraction(squares,size)==2
    print('Affine group sharpness checks: passed for q=2,3,5,7,11,13')
    print('All tests passed; the numerical moments are illustrative only.')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--f',help='comma-separated descending coefficients')
    parser.add_argument('--g',help='comma-separated descending coefficients')
    parser.add_argument('--limit',type=int,default=10000)
    parser.add_argument('--full',action='store_true',help='scan theoretical cutoff (may be huge)')
    parser.add_argument('--self-test',action='store_true')
    a=parser.parse_args()
    if a.self_test or not (a.f and a.g):
        test()
    else:
        f,g=([int(t) for t in s.split(',')] for s in [a.f,a.g])
        print(compare(f,g,None if a.full else a.limit))

if __name__=='__main__':
    main()
