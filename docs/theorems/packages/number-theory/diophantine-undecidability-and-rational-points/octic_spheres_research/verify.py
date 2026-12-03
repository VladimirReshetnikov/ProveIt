#!/usr/bin/env python3
"""Exact finite checks for paper.tex. Requires SymPy. Not a formal proof.

The compiler and witness construction work for integral polynomial expressions.
The full scale-selection algorithm is given in the paper; this script implements
its explicit C^2 bounds and optional exact algebraic tests, not the higher-order
real quantifier-elimination or projective resolution algorithms.
"""
import argparse
from math import isqrt
from functools import reduce
import sympy as sp
from sympy.solvers.diophantine.diophantine import sum_of_four_squares


def ss(seq):
    return sum(v*v for v in seq)


def four(q):
    q = sp.Rational(q)
    assert q >= 0
    a, b = int(q.p), int(q.q)
    sol = tuple(sp.Rational(int(v), b) for v in sum_of_four_squares(a*b))
    assert ss(sol) == q
    return sol


def circuit(f, variables):
    """Compile selector equations to degree <= 2, with unique gate outputs."""
    s = sp.Symbol('selector')
    h, j = s**3-s-1, s**2-s+6
    g = h*j
    inputs = list(variables)+[s]
    gates, residuals, cache = [], [], {}

    def gate(expr):
        expr = sp.sympify(expr)
        if expr.is_Integer or expr in inputs:
            return expr
        if expr in cache:
            return cache[expr]
        if expr.is_Add or expr.is_Mul:
            args = list(expr.args)
            op = (lambda a,b:a+b) if expr.is_Add else (lambda a,b:a*b)
            val = reduce(lambda a,b: add_gate(op(a,b)), [gate(a) for a in args])
        elif expr.is_Pow and expr.exp.is_Integer and expr.exp >= 0:
            base, exponent = gate(expr.base), int(expr.exp)
            val, power = sp.Integer(1), base
            while exponent:
                if exponent & 1:
                    val = add_gate(val*power)
                exponent >>= 1
                if exponent:
                    power = add_gate(power*power)
        else:
            raise ValueError(f'Not an integral polynomial expression: {expr}')
        cache[expr] = val
        return val

    def add_gate(expr):
        if expr.is_Integer or expr in inputs or any(expr == z for z,_ in gates):
            return expr
        z = sp.Symbol(f'gate{len(gates)}')
        gates.append((z,expr))
        residuals.append(z-expr)
        return z

    residuals.extend([gate(g*f),gate(s*g)])
    b = inputs+[z for z,_ in gates]
    assert all(sp.Poly(q,*b).total_degree()<=2 for q in residuals)

    def evaluate(a, selector, mod=None):
        values = dict(zip(inputs,list(a)+[selector]))
        for z,expr in gates:
            value = expr.subs(values, simultaneous=True)
            values[z] = value if mod is None else int(value)%mod
        out = tuple(values[z] for z in b)
        for q in residuals:
            value = q.subs(values, simultaneous=True)
            assert (value==0) if mod is None else (int(value)%mod==0)
        return out

    return b, residuals, evaluate


def compactify(b, residuals):
    t, a0 = sp.symbols('t a0')
    x = sp.symbols(f'x0:{len(b)}')
    u, w = sp.symbols('u0:4'), sp.symbols('w0:4')
    z = (t,)+x+u+(a0,)
    Y = z+w
    Q = []
    for q in residuals:
        p = sp.Poly(q,*b)
        Q.append(sum(c*t**(2-sum(e))*sp.prod(v**k for v,k in zip(x,e))
                     for e,c in p.terms()))
    Q += [t-ss(x)-ss(u),t+a0*a0-2]
    P = sp.expand(ss(Q))
    R = ss(Y)
    assert sp.Poly(P,*z).total_degree()==4
    assert sp.Poly(P,*z).coeff_monomial(u[0]**4)==1
    assert all(v not in P.free_symbols for v in w)
    return Y, P, R, Q


def rational_lift(b):
    B = ss(b)
    D = 1
    while True:
        a0 = sp.Rational(isqrt(2*D*D), D)
        t = 2-a0*a0
        if 0<t<1 and t*B<1:
            break
        D *= 2
    x = tuple(t*v for v in b)
    u = four(t-ss(x))
    w = four(7-t*t)
    Y = (t,)+x+u+(a0,)+w
    assert ss(Y)==9
    assert tuple(v/t for v in x)==tuple(b)
    return Y


def selector_root(p,e):
    """Hensel lift a simple root of one of h and j to modulus p**e."""
    for f,df in [(lambda x:x**3-x-1, lambda x:3*x*x-1),
                 (lambda x:x*x-x+6,lambda x:2*x-1)]:
        for r in range(p):
            if f(r)%p==0 and df(r)%p:
                modulus = p
                for _ in range(1,e):
                    r += modulus*((-f(r)//modulus * pow(df(r),-1,p))%p)
                    modulus *= p
                    assert f(r)%modulus==0
                assert (r**3-r-1)*(r*r-r+6)%modulus==0
                return r
    raise AssertionError(p)


def modular_lift(b, modulus):
    u = tuple(int(v) for v in sum_of_four_squares(int((1-ss(b))%modulus)))
    point = (1,)+tuple(b)+u+(1,)+(2,1,1,0)
    assert ss(point)%modulus==9%modulus
    return point


def geometric_bound(Y,P,epsilon):
    """Conservative explicit C^2 and curvature threshold; not a smoothness test."""
    d=len(Y)
    C=max(1,sum(abs(c)*3**sum(e) for e,c in sp.Poly(P,*Y).terms()))
    M=1
    while True:
        L=81*M; delta=sp.Rational(C*C,L*L)
        a,b,c=3*delta,64*delta*d,2112*delta*d
        # sqrt(1+a) <= 1+a/2; conservative rational lower curvature.
        if (delta<=sp.Rational(1,4) and b<=sp.Rational(1,4) and c<1
            and a<=1 and a/2+3*b+3*c<=epsilon
            and (2-c)/(2+a+b)>=1-epsilon
            and (2+c)/(2-b)<=1+epsilon and 2*L*L>C*C):
            return int(M),int(C),delta
        M*=2


def unit_ideal(eqs, variables):
    gb=sp.groebner(eqs,*variables,domain=sp.QQ,order='grevlex')
    return len(gb.polys)==1 and gb.polys[0].as_expr()==1


def algebraic_tests(Y,P,R,M):
    """Exact algebraic tests from the proof (may be expensive on large systems)."""
    H=2*M*M*(R**4-9**4)-P**2
    z=tuple(v for v in Y if v in P.free_symbols)
    critical=unit_ideal([sp.diff(P,v) for v in z]+[P**2+2*M*M*9**4],z)
    # For this special construction any singular point with R != 0 has w=0,
    # since partial_w H = 16 M^2 R^3 w. R=0 is excluded by critical above.
    if not critical:
        return False,False
    w=tuple(v for v in Y if v not in z)
    base=H.subs(dict.fromkeys(w,0))
    smooth=unit_ideal([base]+[sp.diff(base,v) for v in z],z)
    return smooth,critical


def run():
    R,P,M=sp.symbols('R P M', nonzero=True)
    expr=((R-9)/(R+9))**3+(R-9)/(R+9)-(P/(M*(R+9)**2))**2
    assert sp.cancel(expr-(2*M*M*(R**4-9**4)-P**2)/(M*M*(R+9)**4))==0
    print('PASS: rational elliptic gate identity')
    s=sp.Symbol('s'); h=s**3-s-1; j=s*s-s+6
    assert sp.discriminant(h,s)==sp.discriminant(j,s)==-23
    assert sp.Poly(h,s).is_irreducible and sp.Poly(j,s).is_irreducible
    assert sp.rem(h*j,h,s)==sp.rem(h*j,j,s)==0
    print('PASS: irreducible selectors, shared discriminant -23, fixed fields')
    primes=list(sp.primerange(2,1001))
    for p in primes:
        selector_root(int(p),3)
    print(f'PASS: simple-root selector and Hensel lifts modulo p^3 for {len(primes)} primes <= 1000')

    v=sp.Symbol('input0')
    for f,a in [(v-1,[sp.Integer(1)]),(v*v-2,None)]:
        b,qs,ev=circuit(f,[v]); Y,P,R,residuals=compactify(b,qs)
        m,C,delta=geometric_bound(Y,P,sp.Rational(1,100))
        print(f'Example f={f}: {len(b)} circuit coordinates, {len(Y)} total coordinates; '
              f'C2-bound scale M={m}, coefficient norm C={C}')
        if a is not None:
            pt=rational_lift(ev(a,sp.Integer(0)))
            sub=dict(zip(Y,pt))
            assert all(q.subs(sub, simultaneous=True)==0 for q in residuals)
            assert R.subs(sub, simultaneous=True)==9
            assert P.subs(sub, simultaneous=True)==0
            print('  PASS: exact rational lift; t=',pt[0],'; first input decoded=',pt[1]/pt[0])
        for p in [2,3,5,7,17,23,31]:
            e=3; modulus=p**e
            pt=modular_lift(ev([0],selector_root(p,e),modulus),modulus)
            sub=dict(zip(Y,pt))
            assert all(int(q.subs(sub, simultaneous=True))%modulus==0 for q in residuals)
            assert int(P.subs(sub, simultaneous=True))%modulus==0
            assert int(R.subs(sub, simultaneous=True))%modulus==9%modulus
        print('  PASS: full compact lifts modulo p^3 for p=2,3,5,7,17,23,31')
    # Toy algebraic example isolates scale tests, not a full compiled input.
    z=sp.Symbol('z'); w=sp.symbols('w0:4'); Y=(z,)+w
    P=z*z+1; R=ss(Y)
    assert algebraic_tests(Y,P,R,1)==(True,True)
    print('PASS: both exact algebraic scale tests on toy P=z^2+1, M=1')
    print('Finite checks completed. No claim of machine verification of the theorem.')

if __name__=='__main__':
    run()
