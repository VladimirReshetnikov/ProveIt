#!/usr/bin/env python3
"""Exact finite certificates for common_discriminant.tex; Python 3, stdlib only.

This script verifies polynomial identities, primality and the finite local
squareclass certificates. It does NOT prove the imported squarefree theorem
or replace the global number-theoretic proof in the manuscript.
"""
from fractions import Fraction
from math import gcd, isqrt, prod
import argparse

# Polynomials, ascending coefficient order.
def add(a, b):
    return tuple((a[i] if i < len(a) else 0) +
                 (b[i] if i < len(b) else 0) for i in range(max(len(a), len(b))))

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return tuple(c)

def scale(a, n):
    return tuple(x*n for x in a)

def ev(a, x):
    s = 0
    for v in reversed(a):
        s = s*x + v
    return s

def rem_mod(a, b, p):
    a = [x % p for x in a]
    b = [x % p for x in b]
    assert b[-1] != 0
    while len(a) >= len(b):
        if a[-1]:
            c = a[-1]*pow(b[-1], -1, p) % p
            for j, v in enumerate(b):
                a[len(a)-len(b)+j] = (a[len(a)-len(b)+j] - c*v) % p
        a.pop()
    return tuple(a)

def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))

H = (11, 50, 64)
T = (3, 8)
B = (30, 275, 977, 1600, 1024)
D = add(add((65,), scale(B, -73)), scale(mul(B, B), -432))
M = 3720
FACTORS = [(19, 100, 128), (25, 100, 128), (823, 7425, 26379, 43200, 27648)]
WITNESS_PRIMES = (11, 17, 43, 67, 757, 1201)

def verify():
    assert M == 8*3*5*31
    assert add(mul(H, H), (-1, 0, 0, 0, 0)) == scale(B, 4)
    assert D == scale(mul(mul(FACTORS[0], FACTORS[1]), FACTORS[2]), -1)
    assert D == scale(mul(add(scale(B, 16), (-5,)), add(scale(B, 27), (13,))), -1)
    for f, disc in zip(FACTORS[:2], (272, -2800)):
        assert f[1]**2-4*f[0]*f[2] == disc
        assert disc < 0 or isqrt(disc)**2 != disc
    f = FACTORS[2]
    p = 11
    monic = tuple(x*pow(f[-1], -1, p) % p for x in f)
    assert monic == (4, 0, 9, 5, 1)
    assert all(any(rem_mod(monic, (a, 1), p)) for a in range(p))
    assert all(any(rem_mod(monic, (a, b, 1), p)) for a in range(p) for b in range(p))
    print('PASS: irreducible factor degrees 2, 2, 4 (quartic mod 11)')
    d0, d2 = ev(D, 0), ev(D, 2)
    assert d2 == -489805606279 == -prod(WITNESS_PRIMES)
    assert len(set(WITNESS_PRIMES)) == 6 and all(map(prime, WITNESS_PRIMES))
    assert gcd(d0, d2) == 1 and gcd(M, d2) == 1
    print('PASS: squarefree witness', d2, '=', '-'+ ' * '.join(map(str, WITNESS_PRIMES)))
    assert B[0] > 0 and all(x > 0 for x in B)
    assert D[-1] == -432*1024**2
    assert ev(B, 2) % 8 == 0 and ev(D, 2) % 8 == 1
    # Difference of squares construction: b-a=h, ab=f_0(t)-1/4.
    a = add(T, (-1,)); b = mul(add(T, (1,)), add(T, (Fraction(1,4),)))
    assert add(b, scale(a, -1)) == H
    f0 = add(add(mul(mul(T,T),T), scale(mul(T,T), Fraction(1,4))), scale(T,-1))
    assert add(f0, (Fraction(-1,4),)) == mul(a,b)
    # Polynomial check for all three points, in generalized Weierstrass coordinates.
    points = [((1,), scale(add(H,(-1,)),Fraction(1,2))),
              ((-1,), scale(add(H,(1,)),Fraction(1,2))),
              (T, scale(add(add(H,T),(-2,)),Fraction(1,2)))]
    for x,y in points:
        lhs = add(mul(y,y),mul(x,y))
        rhs = add(add(mul(mul(x,x),x),scale(x,-1)),B)
        assert lhs == rhs
    print('PASS: three polynomial rational-point identities')
    # The discriminants are identities in B, not sampled equalities.
    b2,b4,b6,b8 = (1,),(-2,),(0,4),(-1,1)
    delta = add(add(scale(mul(mul(b2,b2),b8),-1),scale(mul(mul(b4,b4),b4),-8)),
                add(scale(mul(b6,b6),-27),scale(mul(mul(b2,b4),b6),9)))
    assert delta == (65,-73,-432)
    # Cubic z^3+a*z^2+b*z+c discriminant a²b²-4b³-4a³c-27c²+18abc.
    a0,b0,c0 = 1,-16,(0,64)
    cubic_disc = add(add((a0*a0*b0*b0-4*b0**3,),scale(c0,-4*a0**3+18*a0*b0)),scale(mul(c0,c0),-27))
    assert cubic_disc == scale(delta,256)
    print('PASS: Weierstrass and cubic discriminant identities')
    for p,expected in [(3,(0,2,6)), (5,(2,1,7)), (31,(6,9,28))]:
        bp = ev(B,2) % p; dp = d2 % p
        count = 1 + sum((y*y+x*y-x**3+x-bp)%p == 0 for x in range(p) for y in range(p))
        assert (bp,dp,count) == expected
        print('PASS: p=%d, B=%d, D=%d, #E=%d' % (p,bp,dp,count))
    def fmod(x,p):
        return (x**3+x*x*pow(4,-1,p)-x+ev(B,2))%p
    assert [fmod(x,5) for x in range(5)] == [2,1,4,2,1]
    rows=[]
    for p,r in [(3,0),(31,11),(31,24)]:
        assert fmod(r,p)==0
        assert (3*r*r+2*r*pow(4,-1,p)-1)%p != 0
        values=[(x-r)%p for x in (1,-1,19)]
        assert all(values)
        bits=[int(pow(x,(p-1)//2,p)==p-1) for x in values]
        rows.append(bits)
        print('PASS: p=%d, r=%d, values=%s, bits=%s' % (p,r,values,bits))
    assert rows == [[0,1,0],[1,0,0],[0,1,1]]
    assert all(any(sum(a*b for a,b in zip(row,[(mask>>j)&1 for j in range(3)]))%2 for row in rows) for mask in range(1,8))
    print('PASS: squareclass matrix has trivial kernel over F_2')
    assert ev(B,2)==33672
    assert [(ev(x,2),ev(y,2)) for x,y in points]==[(1,183),(-1,184),(19,192)]
    print('All finite certificates passed.')

def rho(p):
    # Counts roots mod p^2 of D(2+M n), using only lifts of roots mod p.
    return sum(ev(D, 2+M*(a+p*k))%(p*p)==0
               for a in range(p) if ev(D,2+M*a)%p==0 for k in range(p))

def euler(bound):
    v=1.0
    for p in range(2,bound+1):
        if prime(p):
            r=rho(p)
            assert r < p*p
            v *= 1-r/(p*p)
    print('Illustrative finite Euler product, p <= %d: %.12f' % (bound,v))
    print('Not a certified numerical estimate of the infinite product.')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--euler',type=int,default=1000,help='prime cutoff for illustrative finite product; 0 disables')
    args=parser.parse_args()
    verify()
    if args.euler > 0:
        euler(args.euler)
