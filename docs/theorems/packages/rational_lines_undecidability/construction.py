#!/usr/bin/env python3
"""Effective homogeneous projective -> quartic graph / rigid octic compiler.

Requires Python 3 and SymPy. This is a finite exact algebraic compiler, not
an oracle for rational solvability. Input polynomials must be homogeneous.
"""
from __future__ import annotations
from itertools import combinations_with_replacement
import sympy as S


def multi_indices(total, length):
    if length == 1:
        yield (total,)
    else:
        for a in range(total + 1):
            for rest in multi_indices(total - a, length - 1):
                yield (a,) + rest


def projective_quadrics(T, forms):
    """Return new coordinates, quadratic equations, degree, and index list."""
    polys = [S.Poly(f, *T, domain=S.ZZ) for f in forms]
    polys = [p for p in polys if not p.is_zero]
    if any(not p.is_homogeneous for p in polys):
        raise ValueError('expected homogeneous input forms')
    d = max([1] + [p.total_degree() for p in polys])
    alphas = list(multi_indices(d, len(T)))
    Z = S.symbols(f'z0:{len(alphas)}')
    coord = dict(zip(alphas, Z))
    reps = {}
    q = []
    for i, j in combinations_with_replacement(range(len(Z)), 2):
        key = tuple(a+b for a,b in zip(alphas[i], alphas[j]))
        m = Z[i]*Z[j]
        if key in reps:
            q.append(m-reps[key])
        else:
            reps[key] = m
    for p in polys:
        for beta in multi_indices(d-p.total_degree(), len(T)):
            L = sum(c*coord[tuple(a+b for a,b in zip(alpha,beta))]
                    for alpha,c in p.terms())
            q.append(L**2)
    return Z, q, d, alphas


def compiler(T, forms):
    Z, q, d, alphas = projective_quadrics(T, forms)
    w = S.symbols('w1:6')
    a,b,x = S.symbols('a b x')
    v = (*Z, *w, a,b)
    F = sum(f**2 for f in q) + sum(y**2 for y in w)**2 + (a*a-2*b*b)**2
    return {'Z':Z,'q':q,'d':d,'alphas':alphas,'w':w,'a':a,'b':b,
            'x':x,'v':v,'F':F,'quartic':x-F,'octic':x**3+x-F**2}


def lift(t, d, alphas, scalar=1):
    return tuple(scalar*S.prod(x**a for x,a in zip(t,alpha)) for alpha in alphas)


def invert(Zvalues, d, alphas):
    """Inverse chart on a nonzero solution of the Veronese relations."""
    coord = dict(zip(alphas, map(S.sympify, Zvalues)))
    n = len(alphas[0])
    for j in range(n):
        pure = tuple(d if i==j else 0 for i in range(n))
        c = coord[pure]
        if c != 0:
            t = tuple(coord[tuple((d-1 if k==j else 0)+(1 if k==i else 0)
                                  for k in range(n))]/c for i in range(n))
            if lift(t,d,alphas,c) != tuple(map(S.sympify,Zvalues)):
                raise ValueError('not a Veronese vector')
            return t
    raise ValueError('no nonzero pure coordinate')


def four_squares_mod_minus_one(modulus):
    """Finite modular certificate; NOT a p-adic infinite-sequence constructor."""
    # Pair sums modulo modulus. Small examples only (quadratic complexity).
    pairs = {}
    for a in range(modulus):
        for b in range(a+1):
            pairs.setdefault((a*a+b*b)%modulus, (a,b))
    for r,(a,b) in pairs.items():
        if (-1-r)%modulus in pairs:
            c,d = pairs[(-1-r)%modulus]
            return a,b,c,d
    raise ValueError('no certificate found')


def demo():
    T = S.symbols('T0:3')
    c = compiler(T,[T[0]*T[2]-T[1]**2])
    print('Input projective conic:',T[0]*T[2]-T[1]**2)
    print('Veronese dimension:',len(c['Z']),'quadrics:',len(c['q']))
    print('F (factored sum):',c['F'])
    print('Graph:',c['quartic'])
    print('Octic:',c['octic'])

if __name__=='__main__':
    demo()
