#!/usr/bin/env python3
"""Effective cubic realization. Exact arithmetic, requires SymPy.

The finite tests exercise small instances and the universal identities. The
full constructive search terminates by the proof, not by a runtime bound.
"""
from itertools import combinations_with_replacement, product
from collections import defaultdict
from typing import Iterable
import sympy as sp


def monomial(xs, a):
    return sp.prod(x**e for x, e in zip(xs, a))


def compositions(d, n):
    if n == 1:
        yield (d,)
    else:
        for a in range(d+1):
            for b in compositions(d-a, n-1):
                yield (a,)+b


def quadratic_presentation(xs, equations, d=None):
    """Quadratic scheme presentation via a Veronese embedding, degree >=2.

    xs: original homogeneous coordinates, equations: homogeneous polynomials.
    Returns (z, quadrics, alpha), where z[i] corresponds to xs**alpha[i].
    """
    fs = [sp.Poly(f, *xs, domain=sp.QQ) for f in equations if f != 0]
    if any(not f.is_homogeneous for f in fs):
        raise ValueError('equations must be homogeneous')
    mind = max([2]+[f.total_degree() for f in fs])
    if d is None:
        d = mind
    if d < mind:
        raise ValueError('Veronese degree is too small')
    alpha = list(compositions(d, len(xs)))
    z = sp.symbols(f'z0:{len(alpha)}')
    idx = {a: i for i, a in enumerate(alpha)}
    representative = {}
    q = []
    for i,j in combinations_with_replacement(range(len(z)), 2):
        s = tuple(a+b for a,b in zip(alpha[i], alpha[j]))
        if s in representative:
            k,l = representative[s]
            q.append(z[i]*z[j]-z[k]*z[l])
        else:
            representative[s] = (i,j)
    for f in fs:
        for beta in compositions(d-f.total_degree(),len(xs)):
            ell = sum(c*z[idx[tuple(a+b for a,b in zip(beta,mu))]]
                      for mu,c in f.terms())
            # NOT ell**2: preserve the ideal sheaf scheme-theoretically.
            q.extend(x*ell for x in z)
    q = tuple(sp.Poly(f,*z,domain=sp.QQ).clear_denoms()[1].as_expr() for f in q)
    return z,q,alpha


def pad(z,q,minimum_r=1):
    """Add dummy coordinates to give rank(Dq) >= len(z) on the zero scheme."""
    y = sp.symbols(f'y0:{len(z)}')
    out = list(q)+[a*a for a in y]+[a*b for a in y for b in z]
    out += [sp.Integer(0)]*max(0,minimum_r-len(out))
    return tuple(z)+tuple(y),tuple(out)


def disjoint_union(xs, fs, ys, gs):
    """Both blocks disjoint; homogeneous equations of positive degree only."""
    if set(xs)&set(ys):
        raise ValueError('coordinate blocks overlap')
    if any(sp.Poly(f,*(tuple(xs)+tuple(ys))).total_degree()==0 and f!=0
           for f in tuple(fs)+tuple(gs)):
        raise ValueError('omit an empty block presented by a nonzero constant')
    return tuple(xs)+tuple(ys),tuple(fs)+tuple(gs)+tuple(x*y for x in xs for y in ys)


def local_gadget():
    u,w = sp.symbols('du dw')
    return (u,w),((u*u-13*w*w)*(u*u-17*w*w)*(u*u-221*w*w),)


def cubic_family(v,q):
    """Return coordinates, fixed cubic part, allowed monomials."""
    r = len(q)
    if not r or not v:
        raise ValueError('need at least one quadric and one direction coordinate')
    s = sp.symbols(f's0:{r}')
    t = sp.symbols(f't0:{r}')
    coords = tuple(s)+tuple(t)+tuple(v)
    if len(set(coords))!=len(coords):
        raise ValueError('coordinate names must be distinct from s/t names')
    base = sum(ti*si*si+si*qi for si,ti,qi in zip(s,t,q))
    allowed = []
    for inds in combinations_with_replacement(range(len(coords)),3):
        if any(r<=i<2*r for i in inds) and sum(i<r for i in inds)<=1:
            allowed.append(sp.prod(coords[i] for i in inds))
    return s,t,coords,sp.expand(base),tuple(allowed)


def is_smooth(F,coords):
    """Projective geometric smoothness over Q (not just rational smoothness)."""
    partials = [sp.diff(F,x) for x in coords]+[F]
    for x in coords:
        others = [u for u in coords if u!=x]
        polys = [f.subs(x,1) for f in partials]
        gb = sp.groebner(polys,*others,domain=sp.QQ,order='grevlex')
        if not gb.contains(sp.Integer(1)):
            return False
    return True


def candidates(n):
    """Every integer vector exactly once, ordered by max norm."""
    yield (0,)*n
    H = 1
    while True:
        for a in product(range(-H,H+1),repeat=n):
            if max(map(abs,a))==H:
                yield a
        H += 1


def construct_from_quadrics(v,q):
    """Precondition: rank margin of Lemma 3.1, or empty common zero scheme.
    Return (F,coords) after exhaustive exact search. Enormous worst-case cost.
    """
    s,t,coords,base,allowed = cubic_family(v,q)
    for c in candidates(len(allowed)):
        F = sp.expand(base+sum(ci*mi for ci,mi in zip(c,allowed)))
        if is_smooth(F,coords):
            return F,coords


def construct_projective(xs,equations,minimum_r=1,local=False):
    """Full effective geometry, given homogeneous equations over Q.
    If local=True, add the everywhere-local finite etale gadget.
    This is a total algorithm under the geometric proof's hypotheses;
    the large-dimensional exhaustive search is not intended to be practical.
    """
    xs,equations=tuple(xs),tuple(equations)
    if local:
        ys,gs=local_gadget()
        if any(f!=0 and sp.Poly(f,*xs).total_degree()==0 for f in equations):
            xs,equations=ys,gs
        else:
            xs,equations=disjoint_union(xs,equations,ys,gs)
    z,q,alpha=quadratic_presentation(xs,equations)
    v,Q=pad(z,q,minimum_r)
    F,coords=construct_from_quadrics(v,Q)
    return dict(F=F,coords=coords,r=len(Q),v=v,quadrics=Q,alpha=alpha)


def incidence_coefficients(F,s,t,v):
    """Polynomial coefficient equations for the one-step extension scheme."""
    a=sp.symbols(f'A0:{len(t)}')
    b=sp.symbols(f'B0:{len(v)}')
    lam=sp.Symbol('lambda')
    substitution=dict(zip(tuple(t)+tuple(v),[lam*x for x in a+b]))
    expression=sp.expand(F.subs(substitution,simultaneous=True))
    pol=sp.Poly(expression,lam,*s)
    return a,b,dict(pol.terms())


def check_incidence_identity(F,s,t,v,q):
    a,b,coeff=incidence_coefficients(F,s,t,v)
    r=len(s)
    for i in range(r):
        powers=[0]*(r+1); powers[0]=1; powers[i+1]=2
        assert sp.expand(coeff[tuple(powers)]-a[i])==0
    reduced={k:sp.expand(c.subs(dict.fromkeys(a,0))) for k,c in coeff.items()}
    reduced={k:c for k,c in reduced.items() if c!=0}
    want={}
    for i,qi in enumerate(q):
        powers=[0]*(r+1); powers[0]=2; powers[i+1]=1
        value=sp.expand(qi.subs(dict(zip(v,b)),simultaneous=True))
        if value!=0:
            want[tuple(powers)]=value
    assert reduced==want
    return True
