#!/usr/bin/env python3
"""Exact finite checks for the many-particle overlap proof (Python standard library).
These are identity checks, not a test of the catalogued asymptotic exponent.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb
import json, random

RNG = random.Random(20261203)
counts = defaultdict(int)

def check(name, lhs, rhs):
    if lhs != rhs:
        raise AssertionError(f'{name}: {lhs!r} != {rhs!r}')
    counts[name] += 1

def clean(a):
    return {k:v for k,v in a.items() if v}

def add(a,b,scale=1):
    out=defaultdict(int,a)
    for k,v in b.items(): out[k]+=scale*v
    return clean(out)

def scale(a,c):
    return clean({k:c*v for k,v in a.items()})

def dot(a,b):
    return sum(v*b.get(k,0) for k,v in a.items())

def matrix(n, entries):
    a=[[0]*n for _ in range(n)]
    for i,j,v in entries: a[i][j]=v
    return a

def diag(values):
    return matrix(len(values), ((i,i,x) for i,x in enumerate(values)))

def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

def msub(a,b):
    return [[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]

def mode(a, tensor, slot):
    out=defaultdict(int)
    for idx,v in tensor.items():
        for i in range(len(a)):
            c=a[i][idx[slot]]
            if c:
                key=idx[:slot]+(i,)+idx[slot+1:]
                out[key]+=c*v
    return clean(out)

def action(a,t,k):
    for slot in range(k): t=mode(a,t,slot)
    return t

def derivative(a,da,t,k):
    # Independently propagate constant and first-order terms through each mode.
    c0,c1=t,{}
    for slot in range(k):
        c1=add(mode(a,c1,slot),mode(da,c0,slot))
        c0=mode(a,c0,slot)
    return c1

def direct_action(a,t,k):
    out={}
    n=len(a)
    for dst in product(range(n),repeat=k):
        total=0
        for src,val in t.items():
            p=val
            for i,j in zip(dst,src):p*=a[i][j]
            total+=p
        if total:out[dst]=total
    return out

def sign(p):
    return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))

def coefficients(k,kind):
    ps=list(permutations(range(k)))
    if kind=='symmetric':return {p:1 for p in ps}
    if kind=='alternating':return {p:sign(p) for p in ps}
    if kind=='full':return {tuple(range(k)):1}
    # Non-idempotent, non-self-adjoint group-algebra element is allowed.
    return {p:RNG.choice([-3,-2,-1,1,2,3]) for p in RNG.sample(ps,min(5,len(ps)))}

def orbit_vector(z,J,c):
    idx=(z,)+tuple(J)
    return {tuple(idx[j] for j in p):v for p,v in c.items()}

def embed(rows, active, Js, c):
    out={}
    for i,z in enumerate(active):
        for h,J in enumerate(Js):
            out=add(out,orbit_vector(z,J,c),rows[i][h])
    return out

def sample_matrix(m,d):
    return [[RNG.randint(-3,3) for _ in range(d)] for _ in range(m)]

def mm_form(X,U,V):
    return sum(V[i][h]*X[i][j]*U[j][h] for i in range(len(X))
               for j in range(len(X)) for h in range(len(U[0])))

def witness_tests():
    for k in range(2,6):
      for kind in ('symmetric','alternating','full','mixed'):
        c=coefficients(k,kind); norm2=sum(v*v for v in c.values())
        m=2; n=8; P=range(m); Q=range(m,2*m); S=range(2*m,n)
        Js=list(combinations(S,k-1)); L=len(Js)
        assert L>0
        vs=[orbit_vector(z,J,c) for z in list(P)+list(Q) for J in Js]
        for i,v in enumerate(vs):
            for j,w in enumerate(vs):
                check('orthogonal_regular_orbits',dot(v,w),norm2 if i==j else 0)
        I=diag([1]*n); flip=diag([1]*m+[-1]*m+[1]*(n-2*m))
        for _ in range(3):
          X=sample_matrix(m,m)
          K=matrix(n,[(Q[i],P[j],X[i][j]) for i in range(m) for j in range(m)]
                      +[(P[j],Q[i],-X[i][j]) for i in range(m) for j in range(m)])
          N=matrix(n,[(Q[i],P[j],X[i][j]) for i in range(m) for j in range(m)])
          for B in (1,2,3):
            U=[sample_matrix(m,L) for _ in range(B)]
            V=[sample_matrix(m,L) for _ in range(B)]
            target=sum(mm_form(X,u,v) for u,v in zip(U,V))*norm2
            us=[embed(u,P,Js,c) for u in U]; vs=[embed(v,Q,Js,c) for v in V]
            # Unrestricted ordinary derivative.
            f=sum(dot(v,derivative(I,N,u,k)) for u,v in zip(us,vs))
            g=f+sum(dot(u,derivative(I,N,v,k)) for u,v in zip(us,vs))
            check('unrestricted_overlap',f,target);check('unrestricted_return',g,target)
            # SO first jet is A K. At I the return jet vanishes.
            f=sum(dot(v,derivative(I,K,u,k)) for u,v in zip(us,vs))
            g=f+sum(dot(u,derivative(I,K,v,k)) for u,v in zip(us,vs))
            check('SO_identity_overlap',f,target);check('SO_identity_return_cancels',g,0)
            dflip=mm(flip,K)
            f=sum(dot(v,derivative(flip,dflip,u,k)) for u,v in zip(us,vs))
            g=f+sum(dot(u,derivative(flip,dflip,v,k)) for u,v in zip(us,vs))
            check('SO_sign_flip_overlap',f,-target);check('SO_sign_flip_return',g,-2*target)
            # Fixed-spectrum conjugation derivative [K,A]. Include zero eigenvalue,
            # negative eigenvalue and an exactly rational tiny gap.
            for a,b in [(1,0),(2,-3),(F(1000001,1000000),F(999999,1000000)),(-2,1)]:
                A=diag([a]*m+[b]*m+[a]*(n-2*m)); DA=msub(mm(K,A),mm(A,K))
                factor=(a-b)*a**(k-1)
                f=sum(dot(v,derivative(A,DA,u,k)) for u,v in zip(us,vs))
                g=f+sum(dot(u,derivative(A,DA,v,k)) for u,v in zip(us,vs))
                check('fixed_spectrum_overlap',f,factor*target)
                check('fixed_spectrum_return',g,2*factor*target)
            proj=diag([1]*m+[0]*m+[1]*(n-2*m))
            for u,v in zip(us,vs):
                t=add(u,v); pt=action(proj,t,k)
                check('projector_probability',dot(t,pt),dot(pt,pt))
                check('projector_idempotent',action(proj,pt,k),pt)

def mode_tests():
    for k in (2,3,4):
      n=3
      for _ in range(6):
        a=sample_matrix(n,n)
        t=clean({idx:RNG.randint(-2,2) for idx in product(range(n),repeat=k)})
        check('mode_contraction_vs_direct',action(a,t,k),direct_action(a,t,k))

def jet_mul(a,b):
    out=defaultdict(F)
    for i,x in a.items():
      for j,y in b.items():
        if not i&j:out[i|j]+=x*y
    return clean(out)

def jet_pow(a,k):
    o={0:F(1)}
    for _ in range(k):o=jet_mul(o,a)
    return o

def jet_tests():
    # Test squarefree Taylor composition for a smooth reciprocal at a
    # nonzero rational base: (b+h)^(-1) = 1/b - h/b^2 + h^2/b^3 - h^3/b^4.
    for _ in range(50):
        b=F(RNG.choice([1,2,3,4]),RNG.choice([1,2,3]));h=clean({i:F(RNG.randint(-3,3),2) for i in range(1,8)})
        inv={}
        for k in range(4): inv=add(inv,jet_pow(h,k),(-1)**k/b**(k+1))
        check('squarefree_reciprocal',jet_mul(add({0:b},h),inv),{0:F(1)})
    # Confirm mixed derivative of return amplitude is a sum of both orientations.
    for _ in range(50):
        n=3; D=sample_matrix(n,n); A=sample_matrix(n,n)
        u=[RNG.randint(-3,3) for _ in range(n)]; h=[RNG.randint(-3,3) for _ in range(n)]; j=[RNG.randint(-3,3) for _ in range(n)]
        y=[{0:u[i],2:h[i],4:j[i]} for i in range(n)]; ans={}
        for a in range(n):
          for b in range(n): ans=add(ans,jet_mul(jet_mul(y[a],{0:A[a][b],1:D[a][b]}),y[b]))
        expected=sum((j[a]*h[b]+h[a]*j[b])*D[a][b] for a in range(n) for b in range(n))
        check('squarefree_return_coefficient',ans.get(7,0),expected)

def exponent_tests():
    for k in range(2,15):
      for rho in [F(0),F(1,3),F(1),F(7,2),F(10)]:
        c=k-1+rho; x,y,z=sorted([F(1),F(1),c],reverse=True)
        omega=x+y+max(F(0),(x+y)*z-x*y)**2/(4*x*y*z)
        E=k+rho+1/(4*c)
        check('rectangular_specialization',omega,E)
        check('strict_exponent_gap',E>k+rho,True)
        check('state_dimension_exponent',E/(k+rho),1+1/(4*c*(k+rho)))

if __name__=='__main__':
    witness_tests();mode_tests();jet_tests();exponent_tests()
    print(json.dumps({'seed':20261203,'status':'PASS','total_checks':sum(counts.values()),
      'by_identity':dict(sorted(counts.items())),
      'scope':'Exact finite integer/rational identities; not a proof of asymptotics, an implementation of the catalogued fast backend, or a formal proof assistant check.'},indent=2))
