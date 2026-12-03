#!/usr/bin/env python3
"""Compile quadratic residual lists into the homogeneous octic billiard family.

The output stores P sparsely and H in its exact factored representation.
All computations are exact. Requires SymPy for polynomial construction.
"""
from __future__ import annotations
import argparse
import json
from fractions import Fraction
from pathlib import Path
import sympy as sp


def compile_instance(data, epsilon=Fraction(1, 10)):
    epsilon = Fraction(epsilon)
    if not 0 < epsilon <= Fraction(1, 2):
        raise ValueError('epsilon must be in (0,1/2]')
    n0 = data['n']
    if not isinstance(n0, int) or n0 < 1 or not data['residuals']:
        raise ValueError('expected n >= 1 and nonempty residual list')
    n = n0 + (n0 % 2)
    # W coordinate order: t,x_1,...,x_n,u_1,...,u_4,xi,b_1,...,b_4,c_1,...,c_4
    wn = ['t'] + [f'x{i+1}' for i in range(n)] + [f'u{i+1}' for i in range(4)] + ['xi'] + [f'b{i+1}' for i in range(4)] + [f'c{i+1}' for i in range(4)]
    W = sp.symbols(' '.join(wn))
    t, x, u, xi, b = W[0], W[1:1+n], W[1+n:5+n], W[5+n], W[6+n:10+n]
    Q = []
    for q in data['residuals']:
        h = 0
        for term in q:
            coeff, exps = term['coefficient'], term['exponents']
            if not isinstance(coeff, int) or len(exps) != n0 or any(not isinstance(a, int) or a < 0 for a in exps) or sum(exps) > 2:
                raise ValueError(f'invalid quadratic term: {term!r}')
            h += coeff*t**(2-sum(exps))*sp.prod(v**a for v,a in zip(x,exps))
        Q.append(h)
    if n != n0:
        Q.append(t*x[-1])  # homogenization of dummy residual x_n=0
    A = t-sum(v*v for v in x+u)
    B = 2*t+2*xi**2-1
    P0 = sp.Poly(sum(v*v for v in Q+[A,B]+list(b)), *W, domain=sp.ZZ)
    assert P0.TC() == 1
    names = ['z','e'] + ['Y_'+s for s in wn]
    X = sp.symbols(' '.join(names))
    z,e,Y = X[0],X[1],X[2:]
    RY = sum(y*y for y in Y)
    homogenized = sum(coeff*12**sum(alpha)*5**(4-sum(alpha))*e**(4-sum(alpha))*sp.prod(y**a for y,a in zip(Y,alpha)) for alpha,coeff in P0.terms())
    P = sp.Poly(homogenized+(25*e*e-144*RY)**2+z*z*(e*e+RY),*X,domain=sp.ZZ)
    assert all(sum(alpha)==4 for alpha,_ in P.terms())
    C = max(1,sum(abs(int(coeff)) for _,coeff in P.terms()))
    D = len(X)
    scale = Fraction(100*C*D,1)/epsilon
    M = (scale.numerator+scale.denominator-1)//scale.denominator
    delta=Fraction(D*C*C,2*M*M)
    assert D%2==0 and delta <= epsilon/100
    def sparse(poly):
        return [{'coefficient':int(v),'exponents':list(a)} for a,v in poly.terms()]
    return {
        'format':'octic-billiards-v1', 'input_n':n0, 'padded_n':n,
        'W_coordinates':wn, 'X_coordinates':names, 'dimension':D,
        'epsilon':str(epsilon),'P0_terms':sparse(P0),'P_terms':sparse(P),
        'C':C,'M':M,'delta':str(delta),'degree':8,
        'H_exact_expression':'2*M^2*((sum_i X_i^2)^4-1)-P(X)^2',
        'similarity':'block diagonal [[1,1],[1,-1]]; H_prime(p)=2^8 H(T*p/2)',
        'known_pole':[1]+[0]*(D-1),
    }


def poly_eval(terms, x):
    return sum(term['coefficient']*sp.prod(v**a for v,a in zip(x,term['exponents'])) for term in terms)


def poly_gradient(terms,x):
    return tuple(sum(term['coefficient']*term['exponents'][j]*sp.prod(v**(a-(i==j)) for i,(v,a) in enumerate(zip(x,term['exponents']))) for term in terms if term['exponents'][j]) for j in range(len(x)))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def norm2(x):
    return dot(x,x)


def H_eval(c,x):
    R=norm2(x)
    P=poly_eval(c['P_terms'],x)
    return 2*c['M']**2*(R**4-1)-P**2


def H_gradient(c,x):
    R=norm2(x)
    P=poly_eval(c['P_terms'],x)
    g=poly_gradient(c['P_terms'],x)
    return tuple(16*c['M']**2*R**3*v-2*P*d for v,d in zip(x,g))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input', type=Path)
    p.add_argument('output', type=Path)
    p.add_argument('--epsilon',default='1/10')
    args=p.parse_args()
    result=compile_instance(json.loads(args.input.read_text()),Fraction(args.epsilon))
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(f"D={result['dimension']}, C={result['C']}, M={result['M']}, terms(P)={len(result['P_terms'])}, delta={result['delta']}")

if __name__=='__main__':
    main()
