#!/usr/bin/env python3
"""Exact finite checks of the uniform jet theorem (not a formal proof).

Uses integer arithmetic and SymPy's exact QQ(T) linear algebra. All tests
of moving configurations are symbolic in T, not specializations at algebraic
parameters.
"""
from itertools import product
from math import factorial, comb, prod
import sympy as sp
from sympy.polys.matrices import DomainMatrix

T, h = sp.symbols('T h')
K = sp.QQ.frac_field(T)


def multinomial(c):
    return factorial(sum(c)) // prod(factorial(v) for v in c)


def bound(d):
    m = d + 1
    return multinomial([m]*m) - 1


def check_combinatorics():
    for m in range(2, 8):
        top = multinomial([m]*m)
        # Exhaustively check all column-multiplicity profiles for modest m.
        # Monotonicity proves the result for all m in the manuscript.
        if m <= 5:
            for c in product(range(m+1), repeat=m):
                assert multinomial(c) <= top
                for j in range(m):
                    if c[j] < m:
                        z = list(c)
                        z[j] += 1
                        assert multinomial(z) >= multinomial(c)
        print(f'd={m-1}: universal bound {top-1}')


def check_wronskian():
    # High-degree monomials: derivative orders 0,...,L-1 suffice even
    # when the largest degree is very large. Use the Vandermonde identity
    # at T=1, and a fully symbolic sharp tensor identity separately.
    degrees = [0, 1, 7, 101, 1009, 65537]
    L = len(degrees)
    W = sp.Matrix([[prod(range(e-j+1, e+1)) if j <= e else 0
                    for e in degrees] for j in range(L)])
    vandermonde = prod(degrees[j]-degrees[i]
                       for i in range(L) for j in range(i+1,L))
    assert W.det() == vandermonde != 0
    for L in range(1, 11):
        tensor = sum((-1)**(L-1-j)*comb(L-1,j)*T**(L-1-j)*(T+h)**j
                     for j in range(L))
        assert sp.expand(tensor) == h**(L-1)
    print('Wronskians: exact Vandermonde check; sharp separated-tensor identities L=1..10')


def rank(rows):
    """Exact rank over Q(T); no numerical substitutions."""
    return DomainMatrix.from_list([[K.convert(v) for v in row]
                                   for row in rows], K).rank()


def jets_circle(seeds, q):
    """Row-cleared tensor evaluation over Q(T)[h]/(h^(q+1)).

    A stereographic node u(T) has homogeneous coordinates
    [1+u^2,1-u^2,2u]. This is p=(1,x,y) multiplied by 1+u^2,
    a diagonal unit. The first (constant) coordinate remains index 0.
    Infinity is (-1,0) with homogeneous coordinates [1,-1,0].
    """
    ncols = 9*(q+1)
    rows, rhs = [], []
    for u in seeds:
        if u is None:
            p = [sp.Integer(1),sp.Integer(-1),sp.Integer(0)]
        else:
            p = [1+u*u,1-u*u,2*u]
        # The left factor is constant in h, the right factor is shifted.
        p = [sp.cancel(v) for v in p]
        coeff = [[sp.cancel(sp.diff(v,T,j)/factorial(j))
                  for v in p] for j in range(q+1)]
        for k in range(q+1):
            row = [sp.Integer(0)]*ncols
            for j in range(k+1):
                for a,b in product(range(3), repeat=2):
                    row[9*j+3*a+b] = sp.cancel(p[a]*coeff[k-j][b])
            rows.append(row)
            rhs.append(sp.Integer(0))
    for a,b in product([1,2], repeat=2):
        row = [sp.Integer(0)]*ncols
        row[3*a+b] = sp.Integer(1)
        rows.append(row)
        rhs.append(sp.Integer(a==b))
    a = rank(rows)
    b = rank([row+[v] for row,v in zip(rows,rhs)])
    return a,b


def check_circle():
    # Three four-point orbits: a fixed square and its rotations by +/-
    # 2 arctan(T^k). Rotation on the stereographic coordinate is the
    # fractional linear map u -> (u+v)/(1-u*v).
    fixed = [sp.Integer(0), sp.Integer(1), None, sp.Integer(-1)]
    for k in (1, 7):
        v = T**k
        def rotate(u,v):
            return -1/v if u is None else sp.cancel((u+v)/(1-u*v))
        seeds = fixed+[rotate(u,v) for u in fixed]+[rotate(u,-v) for u in fixed]
        results = [jets_circle(seeds,q) for q in range(3)]
        assert results[0][0] == results[0][1]
        assert results[1][0] == results[1][1]
        assert results[2][0]+1 == results[2][1]
        print(f'three squares, exponent {k}: jet ranks (matrix, augmented) {results}')
    # Positive example: five distinct moving or fixed circle nodes.
    seeds = [sp.Integer(0),sp.Integer(1),None,T,T**2+2]
    results = [jets_circle(seeds,q) for q in range(3)]
    assert all(a==b for a,b in results)
    print(f'five circle nodes: jet ranks (matrix, augmented) {results}')


if __name__ == '__main__':
    check_combinatorics()
    check_wronskian()
    check_circle()
    print('All exact finite checks passed. The general result uses the written proof.')
