#!/usr/bin/env python3
"""Exact rational regressions for characteristic-polynomial filtering.

This validates finite examples, including all polynomial words in the model
algebras by a computed spanning basis. It is not a proof of the universal theorem.
Requires SymPy (tested with 1.14.0). No network access or repository mutation.
"""
from __future__ import annotations
import json
import random
from pathlib import Path
import sympy as sp

X = sp.Symbol('X')
COUNT = 0
RECORDS = []


def check(condition, label):
    global COUNT
    COUNT += 1
    if not condition:
        raise AssertionError(label)


def zero(a):
    return a == sp.zeros(a.rows, a.cols)


def polynomial_matrix(p, a):
    p = sp.Poly(p, X, domain=sp.QQ)
    out = sp.zeros(a.rows)
    for c in p.all_coeffs():
        out = out * a + c * sp.eye(a.rows)
    return out


def primary_filter(a, lam):
    """p=q/q(lam), where charpoly=(X-lam)^m q and q(lam)!=0."""
    cp = sp.Poly(a.charpoly(X).as_expr(), X, domain=sp.QQ)
    q = cp
    factor = sp.Poly(X-lam, X, domain=sp.QQ)
    m = 0
    while q.eval(lam) == 0:
        q, rem = sp.div(q, factor)
        check(rem.is_zero, 'factor divides characteristic polynomial')
        m += 1
    p = sp.Poly(q.as_expr()/q.eval(lam), X, domain=sp.QQ)
    f = polynomial_matrix(p, a)
    check(p.eval(lam) == 1, 'filter normalized at requested eigenvalue')
    check(zero((a-lam*sp.eye(a.rows))**m * f), 'Cayley-Hamilton image condition')
    check(cp == factor**m*q, 'exact root multiplicity factorization')
    return f, p, m


def columns(vectors, n):
    return sp.Matrix.hstack(*vectors) if vectors else sp.zeros(n, 0)


def intersection_basis(ops, lambdas):
    n = ops[0].rows if ops else 0
    u = sp.eye(n)
    selected = []
    for i, (a, lam) in enumerate(zip(ops, lambdas)):
        z = (a-lam*sp.eye(n))**n * u
        k = columns(z.nullspace(), u.cols)
        unew = u*k
        if unew.cols < u.cols:
            selected.append(i)
        u = unew
    check(len(selected) <= n-u.cols, 'finite intersection dimension bound')
    for a, lam in zip(ops, lambdas):
        check(zero((a-lam*sp.eye(n))**n*u), 'intersection satisfies all indices')
    return u, selected


def restrict_to(a, u):
    if u.cols == 0:
        return sp.zeros(0)
    c = columns([u.gauss_jordan_solve(a*u[:, i])[0] for i in range(u.cols)], u.cols)
    check(a*u == u*c, 'restriction identity')
    return c


def algebra_basis(generators):
    """Compute a basis stable under all generators, proving word spanning."""
    n = generators[0].rows
    basis = [sp.eye(n)]
    flat = sp.Matrix(basis[0]).reshape(n*n, 1)
    at = 0
    while at < len(basis):
        b = basis[at]
        at += 1
        for g in generators:
            v = (g*b).reshape(n*n, 1)
            candidate = flat.row_join(v)
            if candidate.rank() > len(basis):
                basis.append(g*b)
                flat = candidate
    for g in generators:
        for b in basis:
            check(flat.row_join((g*b).reshape(n*n, 1)).rank() == len(basis),
                  'computed algebra basis closed under generators')
    return basis


def unimodular(n, rng):
    a = sp.eye(n)
    for _ in range(5):
        i, j = rng.sample(range(n), 2)
        e = sp.eye(n)
        e[i, j] = rng.choice([-2, -1, 1, 2])
        a = e*a
    check(a.det() == 1, 'basis change unimodular')
    return a


def run_main_model(seed):
    """Nonnormal twist, nonsemisimple common operator, nilpotent seed.

    Blocks: a 2x2 useful block, two 1x1 twist-exchanged blocks,
    and an excluded common-character block.
    """
    rng = random.Random(seed)
    theta = sp.Integer(rng.choice([1, 2, 3, 5]))
    mu = theta + 3
    outside = theta - 7
    h = theta + 10
    gap = sp.Integer(rng.choice([2, 3, 4, 5]))
    nil = sp.Matrix([[0, 1], [0, 0]])
    t = sp.diag(theta*sp.eye(2)+nil, theta, theta, outside)
    r = sp.diag(mu*sp.eye(2)+2*nil, mu, mu, mu+1)
    b = sp.diag(h*sp.eye(2), h-gap, h+gap, h)
    bp = sp.diag(h*sp.eye(2), h+gap, h-gap, h)
    d = sp.diag(nil, 1, 1, 0)
    s = sp.diag(nil.T, sp.Matrix([[0, 1], [1, 0]]), 0)
    z = unimodular(5, rng)
    zi = z.inv()
    t, r, b, bp, d, s = [z*a*zi for a in (t, r, b, bp, d, s)]
    family = [t, r, b, bp, d, sp.eye(5), sp.zeros(5)]
    check(all(a*c == c*a for a in family for c in family), 'target family commutes')
    check(s*b == bp*s, 'twist intertwining holds')
    check(s*t != t*s, 'twist does not commute with common operator')
    # Common-family aliases model arbitrarily large redundant index families.
    common_b = [t, r, t+r, t*r, t**2, r**2, 2*t-r, sp.eye(5)]
    common_a = [theta, mu, theta+mu, theta*mu, theta**2, mu**2, 2*theta-mu, sp.Integer(1)]
    common = [sp.diag(a, b0) for a, b0 in zip(common_a, common_b)]
    uboth, selected = intersection_basis(common, common_a)
    p = sp.eye(6)
    for i in selected:
        fi, _, _ = primary_filter(common[i], common_a[i])
        p = fi*p
    pv, pw = p[:1, :1], p[1:, 1:]
    check(pv == sp.eye(1), 'source filter fixes source block')
    check(zero((t-theta*sp.eye(5))**5*pw), 'common filter range')
    check((pw*d*s).trace() == 1, 'common filter preserves required nonzero trace')
    check(pw*pw != pw, 'filter need not be a projector')
    # Check trace identity for ALL words: verify on a closed algebra basis.
    common_span = algebra_basis(common[:2])
    for a in common_span:
        check((a[1:, 1:]*d*s).trace() == a[0, 0], 'all-word trace identity')
    # Find every intertwining relation within the full target family.
    relations = [(i, j) for i, a in enumerate(family) for j, b0 in enumerate(family)
                 if s*a == b0*s]
    deltas = [family[i]-family[j] for i, j in relations]
    basis_full = algebra_basis(family)
    for delta in deltas:
        for a in basis_full:
            check((delta*a*d*s).trace() == 0, 'cyclic trace annihilates each difference ideal')
    _, chosen_deltas = intersection_basis(deltas, [0]*len(deltas))
    e = sp.eye(5)
    for k in chosen_deltas:
        fi, pol, _ = primary_filter(deltas[k], 0)
        quotient, rem = sp.div(pol-sp.Poly(1, X), sp.Poly(X, X))
        check(rem.is_zero, 'zero filter minus one divisible by X')
        prev = (e*pw*d*s).trace()
        e = fi*e
        check((e*pw*d*s).trace() == prev, 'zero filter preserves twisted trace')
    f = e*pw*d
    check((f*s).trace() == 1 and not zero(f), 'final witness nonzero')
    check(family[4]**2*f == sp.zeros(5), 'selected seed image is nilpotent')
    check(d*f == sp.zeros(5), 'desired seed eigenvalue is zero')
    check(f.rank() == 1, 'explicit surviving image has dimension one')
    w = next(f[:, i] for i in range(5) if f[:, i] != sp.zeros(5, 1))
    expected = [theta, mu, h, h, 0, 1, 0]
    for a, lam in zip(family, expected):
        check(a*w == lam*w, 'joint eigenvector in final image')
    for i, j in relations:
        check(expected[i] == expected[j], 'all intertwining eigenvalue equalities')
    RECORDS.append({'kind':'main', 'seed':seed, 'dimension':5,
                    'common_indices':len(common), 'selected_common':len(selected),
                    'relations':len(relations), 'selected_differences':len(chosen_deltas),
                    'common_algebra_dimension':len(common_span),
                    'full_algebra_dimension':len(basis_full)})


def run_nilpotent_difference(n):
    nil = sp.zeros(n)
    for i in range(n-1):
        nil[i,i+1]=1
    s = sp.zeros(n); s[n-1,n-1]=1
    check(s*nil == sp.zeros(n), 'nonzero twist intertwines nilpotent with zero')
    fi,p,m = primary_filter(nil, 0)
    check(fi == sp.eye(n) and m == n, 'nilpotent difference filter is identity')
    check(s.trace() == 1, 'nonzero trace does not require nonzero twist on eigenvector')
    w=sp.eye(n)[:,0]
    check(nil*w == sp.zeros(n,1), 'common eigenvector for nilpotent difference')
    check(s*w == sp.zeros(n,1), 'twist may kill output eigenvector')
    RECORDS.append({'kind':'nilpotent_difference','dimension':n})


def run_filter_tests():
    cases = [sp.Matrix([[2,1,0],[0,2,0],[0,0,0]]),
             sp.Matrix([[1,2],[3,4]]), sp.zeros(3),
             sp.diag(sp.Matrix([[1,1],[0,1]]),sp.Matrix([[-2,1],[0,-2]]))]
    for a in cases:
        for lam in [-2,0,1,2,7]:
            fi,p,m=primary_filter(a,sp.Integer(lam))
            u=columns(((a-lam*sp.eye(a.rows))**a.rows).nullspace(),a.rows)
            check(zero((fi-sp.eye(a.rows))**a.rows*u), 'unipotent restriction on generalized block')
            c=a**2+3*a+sp.eye(a.rows)
            cu=restrict_to(c,u)
            check((c*fi).trace()==cu.trace(), 'weighted source trace equals primary-block trace')
            if m==0:
                check(zero(fi) and p.eval(lam)==1, 'absent eigenvalue case')
    RECORDS.append({'kind':'primary_filters','cases':len(cases)*5})


def negative_controls():
    # Without word closure, a single matching trace does not transfer eigenvalues.
    av=sp.Matrix([[1]]); bw=sp.Matrix([[0]])
    seedv=sp.eye(1); seedw=sp.eye(1); twist=sp.eye(1)
    check((seedw*twist).trace()==seedv.trace()
          and (bw-sp.eye(1)).det()!=0
          and (av*seedv,bw*seedw)!=(seedv,seedw),
          'singleton Q has matching seed traces but lacks closure and target eigenvalue')
    # A noncommuting pair need not have a common eigenvector, despite positive seed trace.
    a=sp.diag(0,1); b=sp.Matrix([[0,1],[1,0]])
    check(a*b!=b*a, 'negative control is noncommuting')
    for lam in [0,1]:
        u=columns((a-lam*sp.eye(2)).nullspace(),2)
        check((u.row_join(b*u)).rank()>u.cols, 'no common eigenvector on either A eigenline')
    # Source-only finite intersection selection can discard necessary target constraints.
    # This example satisfies the full polynomial trace identity. On V the sole
    # operator is zero, so the empty selected set already realizes U_theta=V.
    # On W the empty product is identity and retains the wrong eigenvalue 1.
    bv=sp.diag(0,1); sv=sp.diag(1,0)
    combined=sp.diag(0,bv)
    source_u,source_selected=intersection_basis([sp.zeros(1)],[0])
    check(source_selected==[], 'source intersection needs no selected operator')
    wrong=sp.eye(2)[:,1]
    check(bv*wrong==wrong and wrong!=sp.zeros(2,1),
          'source-only empty product retains a wrong target eigenvector')
    for word in algebra_basis([combined]):
        check((word[1:,1:]*sv).trace()==word[0,0],
              'source-only hazard still has every polynomial trace identity')
    _,joint_selected=intersection_basis([combined],[0])
    check(joint_selected==[0], 'joint source-target selection retains needed index')
    joint_filter,_,_=primary_filter(combined,0)
    check(zero(bv*joint_filter[1:,1:]), 'joint filter removes wrong target character')
    RECORDS.append({'kind':'negative_controls','count':3})


def main():
    run_filter_tests()
    for seed in range(12):
        run_main_model(seed)
    for n in range(2,6):
        run_nilpotent_difference(n)
    negative_controls()
    out={'status':'PASS','assertions':COUNT,'sympy':sp.__version__,
         'scope':'Exact finite regressions; not universal proof or Lean validation.',
         'records':RECORDS}
    target=Path(__file__).with_name('primary_filter_results.json')
    target.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'status':out['status'],'assertions':COUNT,'records':len(RECORDS),
                      'sympy':sp.__version__,'result':str(target)}))

if __name__=='__main__':
    main()
