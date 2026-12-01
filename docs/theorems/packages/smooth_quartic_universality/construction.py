#!/usr/bin/env python3
"""Exact symbolic compiler for the quartic normal forms in paper.tex.
Requires SymPy. No claim that this implements the upstream single-fold theorem.
The user supplies its polynomial; all downstream steps are effective.
"""
from itertools import count, product
from math import isqrt
from dataclasses import dataclass
import sympy as s

@dataclass
class Compiled:
    a: s.Symbol
    xs: tuple
    equations: tuple
    gates: tuple
    y: tuple
    b: s.Symbol
    t: s.Symbol
    A: s.Symbol
    squares: tuple

    @property
    def P(self):
        return s.expand(sum(q*q for q in self.equations))

    def lift(self, a, b, t, y, reps=None):
        """Unique circuit extension, given branch, source y, and optional reps."""
        d = {self.a:s.sympify(a), self.b:s.sympify(b), self.t:s.sympify(t),
             self.A:s.sympify(a)*(1-b)}
        d.update(zip(self.y, map(s.sympify,y)))
        for w, expr in self.gates:
            d[w] = s.expand(expr.subs(d))
        if self.squares:
            if reps is None:
                raise ValueError('four-square representations required')
            for row, vals in zip(self.squares,reps):
                d.update(zip(row,map(s.sympify,vals)))
        return d


def compile_source(F, a, y, finite_integer_points=False):
    """Input: F in Z[a,y], a parameter, y nonempty tuple of variables.
    Split signed coefficients into two nonnegative arithmetic circuits.
    Returns a list of degree<=2 residuals. Internal names are fresh.
    """
    y=tuple(y)
    assert y and a not in y and len(set(y))==len(y)
    poly=s.Poly(F,a,*y,domain=s.ZZ)
    used={a,*y}
    def fresh(name):
        v=s.Symbol(name)
        while v in used:
            name += '_'; v=s.Symbol(name)
        used.add(v); return v
    b,t,A=[fresh(k) for k in ('b','t','A')]
    gates=[]
    def gate(expr):
        w=fresh(f'g{len(gates)}'); gates.append((w,expr)); return w
    def mul(u,v):
        if u==0 or v==0: return s.Integer(0)
        if u==1: return v
        if v==1: return u
        if u.is_number and v.is_number: return u*v
        return gate(u*v)
    def add(u,v):
        if u==0: return v
        if v==0: return u
        if u.is_number and v.is_number: return u+v
        return gate(u+v)
    pos=neg=s.Integer(0)
    for powers, coeff in poly.terms():
        if not coeff: continue
        term=s.Integer(abs(coeff))
        for var,k in zip((A,*y),powers):
            for _ in range(k): term=mul(term,var)
        if coeff>0: pos=add(pos,term)
        else: neg=add(neg,term)
    residuals=[b*(b-1),(2*t-b)*(3*t-b), A-a*(1-b),
               *(b*v for v in y),(1-b)*(pos-neg),
               *(w-expr for w,expr in gates)]
    reps=()
    if finite_integer_points:
        reps=tuple(tuple(fresh(f'r{i}_{j}') for j in range(4))
                   for i in range(len(y)))
        residuals.extend(sum(v*v for v in row)-2*u-1 for u,row in zip(y,reps))
    xs=(b,t,A,*y,*(w for w,_ in gates),*(v for row in reps for v in row))
    assert all(s.Poly(q,a,*xs).total_degree()<=2 for q in residuals)
    return Compiled(a,xs,tuple(residuals),tuple(gates),y,b,t,A,reps)


def unit_ideal(polys, variables, domain=s.QQ):
    return list(s.groebner(polys,*variables,domain=domain,order='grevlex'))==[1]


def choose_regularization(P,a,xs):
    """Find integer c>0 and nonzero q(a) certifying regular specialized level.
    Also ensure the total hypersurface is smooth over Qbar.
    This algorithm terminates; its runtime can be very large.
    """
    deriv=[s.diff(P,x) for x in xs]
    for c in count(1):
        eq=[4*c*P-1,*deriv]
        if not unit_ideal(eq,xs,s.QQ.frac_field(a)):
            continue
        if not unit_ideal([*eq,s.diff(P,a)],(*xs,a)):
            continue
        gb=s.groebner(eq,*xs,a,domain=s.QQ,order='lex')
        q=next(g for g in gb if g!=0 and g.free_symbols <= {a})
        return c,s.Poly(q,a,domain=s.QQ).clear_denoms()[1].as_expr()


def padding_exponent(q,a):
    """2^k exceeds every complex root modulus of q, by Cauchy's bound."""
    p=s.Poly(q,a,domain=s.QQ)
    assert not p.is_zero
    bound=1 if p.degree()==0 else 1+max(abs(v/p.LC()) for v in p.all_coeffs()[1:])
    k=0
    while 2**k<=bound: k+=1
    return k


def quartic(P,c,z,w):
    return s.expand(c*P+2*z*z+z+2*w*w+w)


def r4(n):
    if n==0: return 1
    assert n>0
    return 8*sum(d for d in s.divisors(n) if d%4)


def r4_bruteforce(n):
    h=isqrt(n)
    # Enumerate two coordinates; count pairs with matching square sum.
    pairs={}
    for u,v in product(range(-h,h+1),repeat=2):
        k=u*u+v*v
        pairs[k]=pairs.get(k,0)+1
    return sum(m*pairs.get(n-k,0) for k,m in pairs.items())


def selftest():
    a,y,z,w=s.symbols('a y z w')
    # A decidable stand-in: exactly one natural witness for a even.
    F=2*y-a
    for finite in (False,True):
        C=compile_source(F,a,(y,),finite)
        P=C.P
        assert s.Poly(P,a,*C.xs).total_degree()==4
        # Two fixed rational sections, independent of a; evaluate symbolically.
        for d in (2,3):
            p=C.lift(a,1,s.Rational(1,d),(0,),[(1,0,0,0)] if finite else None)
            assert all(s.expand(q.subs(p))==0 for q in C.equations)
            assert a not in set().union(*(v.free_symbols for v in p.values() if v!=a))
            assert all(v==a or d% s.denom(v)==0 for v in p.values())
            H=quartic(P,7,z,w)
            assert H.subs({**p,z:0,w:0})==0
            assert s.diff(H,z).subs(z,0)==1
        for n in range(9):
            if n%2==0:
                yy=n//2
                if not finite:
                    p=C.lift(n,0,0,(yy,))
                    assert all(v>=0 for v in p.values())
                    assert all(q.subs(p)==0 for q in C.equations)
                else:
                    assert r4_bruteforce(2*yy+1)==r4(2*yy+1)
        assert s.expand((4*z+1)**2+(4*w+1)**2-(2-8*7*P)-8*quartic(P,7,z,w))==0
    # A separate, small exact regular-value and elimination test.
    x=s.Symbol('x')
    P=x*x+(x-a)**2
    c,q=choose_regularization(P,a,(x,))
    assert c==1 and s.expand(q/(s.Poly(q,a).LC())-(a*a-s.Rational(1,2)))==0
    k=padding_exponent(q,a)
    assert k>=1
    for n in range(20):
        aa=2**k*(2*n+1)
        assert q.subs(a,aa)!=0
    for n in range(1,40,2):
        assert r4(n)==r4_bruteforce(n) and r4(n)>=8*n
    print('PASS: quadratic circuit and quartic identity (both variants)')
    print('PASS: fixed rational sections over Z[1/2] and Z[1/3]')
    print('PASS: toy witness lifts and exact four-square counts')
    print(f'PASS: regularization test c={c}, q(a)={q}, k={k}')
    print('Scope: symbolic and finite tests only; no upstream universal polynomial supplied.')

if __name__=='__main__':
    selftest()
