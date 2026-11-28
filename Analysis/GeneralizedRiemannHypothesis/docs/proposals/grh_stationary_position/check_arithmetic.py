#!/usr/bin/env python3
"""Exact checks for the signed character product, integer interpolation, and Voronoi witness.
Requires Python 3.10+ and SymPy. No source checkout is needed.
"""
from math import factorial, gcd, lcm, prod
from itertools import product
import sympy as S

t, U = S.symbols("t U")

def character_tables(n):
    """All additive exponent tables h : (Z/n)^* -> Z/m for m the group exponent."""
    G = [a for a in range(n) if gcd(a, n) == 1]
    identity = 1 % n
    m = 1
    for g in G:
        order, a = 1, g
        while a != identity:
            a = a*g % n
            order += 1
        m = lcm(m, order)
    tabs = [{identity: 0}]
    for g in G:
        if g in tabs[0]:
            continue
        powers = [identity]
        a = g
        while a not in tabs[0]:
            powers.append(a)
            a = a*g % n
        expanded = []
        for row in tabs:
            for b in range(m):
                if (len(powers)*b-row[a]) % m == 0:
                    expanded.append({r*h % n:(j*b+u) % m
                                     for j, r in enumerate(powers) for h, u in row.items()})
        tabs = expanded
    assert len(tabs) == len(G)
    return G, m, tabs

def check(n, d):
    G, m, tabs = character_tables(n)
    cycl = S.Poly(S.cyclotomic_poly(m,t),t,domain=S.ZZ)
    def red(x):
        return S.Poly(x,t,domain=S.ZZ).rem(cycl).as_expr()
    roots_of_unity = [red(t**j) for j in range(m)]
    beta = {}
    for a in range(n):
        F = n**d * (S.bernoulli(d+1,U+S.Rational(a,n))-S.bernoulli(d+1,S.Rational(a,n)))/(d+1)
        Q = S.Poly(factorial(d+1)*F, U,domain=S.QQ)
        assert all(S.denom(z)==1 for z in Q.all_coeffs())
        beta[a] = int(Q.nth(1))
        assert beta[a] == factorial(d+1)*n**d*S.bernoulli(d,S.Rational(a,n))
        for u in range(1,9):
            assert Q.eval(u) == factorial(d+1)*sum((a+n*i)**d for i in range(u))
            assert (Q.eval(u)-u*beta[a]) % u**2 == 0
    hs = [h for h in tabs if roots_of_unity[h[(-1)%n]] == (-1)**d]
    roots = [red(sum(beta[a]*roots_of_unity[h[a]] for a in G)) for h in hs]
    f = [1] # coefficients in ascending degree of product over h
    for v in roots:
        f = [red((f[j-1] if j else 0) - (v*f[j] if j<len(f) else 0)) for j in range(len(f)+1)]
    assert all(S.sympify(a).is_Integer for a in f) and f[0] != 0
    # The old parity-completed convolution determinant.
    def entry(g,a):
        r = a*pow(g,-1,n)%n if n>1 else 0
        return 2*beta[r] + (r==1%n)*(-1)**(d-1) + (r==(-1)%n)
    old = S.Matrix([[entry(g,a) for a in G] for g in G]).det()
    assert abs(old)==2**len(G)*abs(f[0])
    # The same polynomial as a signed convolution matrix over the integers.
    sign = (-1)**d
    reps = [g for g in G if g < (-g)%n or (g == (-g)%n and sign==1)]
    def signed_entry(g,a):
        r = (a*pow(g,-1,n))%n
        return beta[r] if (-a)%n==a else beta[r]+sign*beta[(-r)%n]
    signed = S.Matrix([[signed_entry(g,a) for a in reps] for g in reps])
    assert signed.charpoly().all_coeffs() == f[::-1]
    factors = [(c**(d-1)-1)*(c**d-1) for c in (1+n,1+2*n)]
    A = prod(factors)
    assert lcm(*factors) % 2 == 0 and lcm(*factors)*gcd(*factors) == A
    X = A*abs(f[0])
    checks=0
    assert A % 2 == 0
    for h,v in zip(hs,roots):
        quo = red(-sum(b*v**i for i,b in enumerate(f[1:])))
        assert red(quo*v)==f[0]
        for c,u in product((1+n,1+2*n), range(1,9)):
            if gcd(c,u)!=1:
                continue
            w = red((A//2)*S.sign(f[0])*quo*factorial(d+1)*d*n*c**(d-1))
            B = red(sum((c*a//(n*u))*a**(d-1)*roots_of_unity[h[a%n]]
                        for a in range(n*u) if gcd(a,n)==1))
            remainder = S.Poly(red((c**d-1)*X-2*w*B),t,domain=S.ZZ)
            assert all(s%u==0 for s in remainder.all_coeffs())
            checks+=1
    return len(hs), checks

if __name__ == '__main__':
    cases=characters=congruences=0
    for n,d in product((1,2,3,4,5,7,8,9,10,12,15,16),range(2,7)):
        h, m = check(n,d)
        cases+=1
        characters+=h
        congruences+=m
    print(f"{cases} modulus/weight pairs; {characters} correct-parity characters; "
          f"{congruences} witness congruences. All exact checks passed.")
