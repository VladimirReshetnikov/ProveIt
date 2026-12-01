#!/usr/bin/env python3
"""Exact finite checks for the anchored spherical Ramsey manuscript.
These test rational linear algebra, not Ramsey verdicts at algebraic points.
Requires Python 3 and SymPy. No random floating-point operations.
"""
import json
import random
from itertools import combinations
from pathlib import Path
import sympy as s


def sphere(t):
    t = s.Matrix(t); q = 1 + t.dot(t)
    return s.Matrix([*(2*t/q), (q-2)/q])


def jacobian(t):
    t = s.Matrix(t); q = 1 + t.dot(t); m = len(t)
    return (2*s.eye(m)/q - 4*t*t.T/q**2).col_join(4*t.T/q**2)


def row(x):
    d = len(x)
    return [s.S.One, *x, *[x[i]**2 for i in range(d-1)],
            *[x[i]*x[j] for i,j in combinations(range(d),2)]]


def wedge(x,z):
    return s.Matrix([*z,*[x[i]*z[j]-x[j]*z[i]
                           for i,j in combinations(range(len(x)),2)]])


def tangent_matrix(ts, weights=None):
    if weights is None: weights = [1]*len(ts)
    cols = []
    for t,w in zip(ts,weights):
        x = sphere(t); J = jacobian(t)
        assert x.dot(x)==1 and x.T*J==s.zeros(1,len(t))
        for j in range(len(t)):
            cols.append(w*wedge(x,J[:,j]))
    return s.Matrix.hstack(*cols)


def check(d):
    D=d*(d+3)//2; n=D+1
    rng=random.Random(20261201+d)
    for tries in range(1,1001):
        ts=[]
        while len(ts)<n:
            t=tuple(rng.randrange(-5,6) for _ in range(d-1))
            if t not in ts: ts.append(t)
        xs=[sphere(t) for t in ts]
        A=s.Matrix([row(x) for x in xs]); ker=A.T.nullspace()
        if len(ker)!=1 or any(v==0 for v in ker[0]): continue
        w=ker[0]
        if sum(int(bool(v>0)) for v in w)<4: w=-w
        choices=[i for i,v in enumerate(w) if v>0]
        mover=None
        for ids in combinations(choices,4):
            if d==2 or s.Matrix.hstack(*[xs[i]-xs[ids[0]] for i in ids[1:]]).rank()==3:
                mover=list(ids); break
        if mover is None: continue
        order=[i for i in range(n) if i not in mover]+mover
        ts=[ts[i] for i in order]; xs=[xs[i] for i in order]
        w=s.Matrix([w[i] for i in order]); break
    else: raise RuntimeError('could not find rational base')
    A=s.Matrix([row(x) for x in xs]); assert A.T*w==s.zeros(D,1)
    # A one-dimensional relation with all nonzero coefficients implies
    # every D-row subset is independent.
    assert len(A.T.nullspace())==1 and all(wi!=0 for wi in w)
    assert all(wi>0 for wi in w[-4:])
    P=[s.Matrix([1,*x]) for x in xs]
    assert sum((wi*p*p.T for wi,p in zip(w,P)),s.zeros(d+1))==s.zeros(d+1)
    # Positive theorem: rank at one, two, three distinct moving vertices.
    ranks=[]
    for m in range(1,4):
        M=tangent_matrix(ts[-m:]); ranks.append(M.rank())
        assert ranks[-1]==m*(d-1)
    W=tangent_matrix(ts[-4:], list(w[-4:])); Z=W.nullspace()
    assert len(Z)==(1 if d==2 else 2)
    v=Z[0]; assert W*v==s.zeros(W.rows,1)
    zz=[jacobian(t)*v[i*(d-1):(i+1)*(d-1),:] for i,t in enumerate(ts[-4:])]
    assert all(x.dot(z)==0 for x,z in zip(xs[-4:],zz))
    assert sum((wi*wedge(x,z) for wi,x,z in zip(w[-4:],xs[-4:],zz)),s.zeros(W.rows,1))==s.zeros(W.rows,1)
    E=sum(wi*z.dot(z) for wi,z in zip(w[-4:],zz)); assert E>0
    # Explicit full quadratic anchor set.
    basis=[s.eye(d)[:,i] for i in range(d)]
    anchors=basis+[-e for e in basis]+[(3*basis[i]+4*basis[j])/5 for i,j in combinations(range(d),2)]
    assert len(anchors)==D and s.Matrix([row(x) for x in anchors]).rank()==D
    print(f'd={d}: D={D}; base found at attempt {tries}; ranks {ranks}; '
          f'four-point kernel dim={len(Z)}; all four weights positive; energy positive; full anchors rank={D}')
    return dict(d=d, D=D, trials=tries, chart_parameters=ts, anchor_count=n-4,
                weights=[str(a) for a in w], tangent_ranks=ranks,
                weighted_kernel_dimension=len(Z), chart_velocity=[str(a) for a in v],
                spatial_velocities=[[str(a) for a in z] for z in zz],
                energy=str(E), full_anchor_rank=D)


def check_lorentz(d):
    n=d+1; J=s.diag(-1,*([1]*d)); I=s.eye(n)
    rng=random.Random(8675309+d)
    def cayley():
        H=s.zeros(n)
        for i,j in combinations(range(n),2):
            H[i,j]=s.Rational(rng.randrange(-5,6),37); H[j,i]=-H[i,j]
        A=J*H; L=(I+A)*(I-A).inv()
        assert L.T*J*L==J
        assert (L-I)*(L+I).inv()==A
        return L
    L=cayley(); R=cayley(); T=R*L.inv(); M=I+T
    a=M.det(); assert a!=0
    P=a*J*M.inv()
    assert P+P.T==a*J
    assert P*T+(P*T).T==a*J
    for k in range(d+2):
        x=sphere(tuple(rng.randrange(-5,6) for _ in range(d-1)))
        p=s.Matrix([1,*x]); lp=L*p; rp=R*p
        lp=lp/lp[0]; rp=rp/rp[0]
        assert (p.T*P*p)[0]==0 and (lp.T*P*rp)[0]==0
    print(f'd={d}: rational Cayley and paired Lorentz certificate identities passed')


if __name__=='__main__':
    data=[check(d) for d in range(3,6)]
    assert [tangent_matrix([(j,) for j in range(m)]).rank() for m in range(1,5)] == [1,2,3,3]
    print("d=2: tangent ranks [1,2,3,3] for one through four distinct points")
    for d in range(2,6): check_lorentz(d)
    Path(__file__).with_name('certificates.json').write_text(json.dumps(data,indent=2)+'\n')
    print('All exact rational checks passed. The rational bases are not claimed non-Ramsey.')
