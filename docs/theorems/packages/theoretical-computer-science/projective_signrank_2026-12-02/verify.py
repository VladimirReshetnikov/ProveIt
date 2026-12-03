#!/usr/bin/env python3
"""Exact finite checks for the block-localization and incidence constructions.
All arithmetic is integer or finite-field arithmetic. No external dependencies.
These tests are not a proof or a sign-rank optimizer.
"""
from itertools import product, combinations
from math import comb, factorial, isqrt
from random import Random
from collections import defaultdict

RNG = Random(20261202)
MONOMIALS = [(i,j) for i in range(5) for j in range(5-i)]

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def sign(x):
    assert x != 0
    return 1 if x > 0 else -1

def ceil_sqrt(p):
    return isqrt(p-1)+1

def equality_factors(s,t):
    return (1,s,s*s), (1-2*t*t,4*t,-2)

def quartic_row(s,alpha):
    return tuple(s**i*alpha**j for i,j in MONOMIALS)

def quartic_col(p,t,beta):
    c=(1,0,-2*p*p,4*p,-2)
    return tuple(sum(c[i+j+l]*factorial(i+j+l)//(factorial(i)*factorial(j)*factorial(l))
                     *(-t)**l*beta**j for l in range(5-i-j))
                 for i,j in MONOMIALS)

def test_quartic():
    total=0
    for p in [2,3,5,7,11,13,17,19,23,29,31]:
        L=ceil_sqrt(p)
        for s,t,a,b in product(range(p),range(p),range(L),range(L)):
            D=s-t+a*b
            assert -p<D<2*p
            f=dot(quartic_row(s,a),quartic_col(p,t,b))
            assert f==1-2*(D*(D-p))**2
            assert (f>0)==(D%p==0)
            total+=1
    print(f'Quartic factorization and modular signs: {total:,} exact cases')


def projective(p,n,priority=None):
    """All projective representatives, normalized by the priority order."""
    order=list(range(n)) if priority is None else list(priority)
    out=[]
    for k,idx in enumerate(order):
        for tail in product(range(p),repeat=n-k-1):
            x=[0]*n; x[idx]=1
            for j,a in zip(order[k+1:],tail): x[j]=a
            out.append(tuple(x))
    return out

def geometry_factors(p,d):
    """Build exact local factors and group labels for the projective theorem."""
    k=(d+1)//2 if d%2 else d//2
    n=d+1
    left=list(range(k)); right=list(range(n-k,n)); mid=list(range(k,n-k))
    X=projective(p,n,left+mid+right)
    Y=projective(p,n,right+mid+left)
    L=ceil_sqrt(p)
    def rg(x): return (x[:k], x[k]//L) if d%2==0 else (x[:k],)
    def cg(y): return (y[-k:], y[k]//L) if d%2==0 else (y[-k:],)
    rlabels=sorted(set(map(rg,X))); clabels=sorted(set(map(cg,Y)))
    ri={g:i for i,g in enumerate(rlabels)}; cj={g:j for j,g in enumerate(clabels)}
    def row_factor(x,g):
        a=rg(x)[0]; v=g[0]
        if d%2: return equality_factors(dot(x[-k:],v)%p,0)[0]
        x0=rg(x)[1]*L; y0=g[1]*L; alpha=x[k]-x0
        s=(dot(x[-k:],v)+y0*alpha+x0*y0)%p
        return quartic_row(s,alpha)
    def col_factor(y,g):
        a=g[0]
        if d%2: return equality_factors(0,(-dot(a,y[:k]))%p)[1]
        x0=g[1]*L; y0=cg(y)[1]*L; beta=y[k]-y0
        t=(-dot(a,y[:k])-x0*beta)%p
        return quartic_col(p,t,beta)
    U=[(ri[rg(x)],[row_factor(x,g) for g in clabels]) for x in X]
    V=[(cj[cg(y)],[col_factor(y,g) for g in rlabels]) for y in Y]
    return X,Y,U,V,len(rlabels),len(clabels)


def glue(U,V,m,n):
    """Literal cleared-denominator integer factors from Theorem 2.1.
    U consists of (row_group, factors indexed by column group), V similarly.
    All groups are consecutively labelled. Variable-sized channels are padded.
    """
    dims=[0]*(m+n-1)
    for i,fs in U:
        for j,f in enumerate(fs): dims[i+j]=max(dims[i+j],len(f))
    for j,fs in V:
        for i,f in enumerate(fs): dims[i+j]=max(dims[i+j],len(f))
    r=max(dims)
    H=max(1,max(abs(a) for _,fs in U+V for f in fs for a in f))
    base=isqrt(1+2*r*H*H)+1
    if base<2: base=2
    E=4*(m+n)**2
    def convert(W):
        result=[]
        for i,fs in W:
            blocks={}
            for j,f in enumerate(fs):
                s=i+j
                w=pow(base,E-(s-2*i)**2)
                blocks[s]=tuple(w*a for a in f)+(0,)*(dims[s]-len(f))
            result.append(blocks)
        return result
    return convert(U),convert(V),sum(dims)


def glued_dot(u,v):
    return sum(dot(u[s],v[s]) for s in u.keys() & v.keys())


def test_geometry():
    total=0
    for p,d in [(2,1),(3,1),(2,2),(3,2),(5,2),(7,2),(2,3),(3,3),(2,4),(3,4),(5,3)]:
        X,Y,U,V,m,n=geometry_factors(p,d)
        G=(p**((d+1)//2)-1)//(p-1)+1
        if d%2==0: G=(p**(d//2)-1)//(p-1)+1; G*= (p+ceil_sqrt(p)-1)//ceil_sqrt(p)
        assert m<=G and n<=G
        A,B,D=glue(U,V,m,n)
        cap=(3 if d%2 else 15)*(m+n-1)
        assert D==cap
        pairs=list(product(range(len(X)),range(len(Y))))
        if len(pairs)>3000: pairs=RNG.sample(pairs,3000)
        for i,j in pairs:
            ri,uf=U[i]; cj,vf=V[j]
            expected=1 if dot(X[i],Y[j])%p==0 else -1
            assert sign(dot(uf[cj],vf[ri]))==expected
            assert sign(glued_dot(A[i],B[j]))==expected
        total+=len(pairs)
        print(f'  PG({d},{p}): {len(X):,} points, {m}x{n} groups, dimension {D}, {len(pairs):,} pairs')
    print(f'Projective incidence: {total:,} exact local and global sign checks')


def test_designs():
    total=0
    for p,d in [(2,1),(3,1),(2,2),(3,2),(5,2),(2,3),(3,3),(2,4)]:
        X=projective(p,d+1)
        K=(p**d-1)//(p-1); lam=(p**(d-1)-1)//(p-1)
        masks=[sum(1<<j for j,y in enumerate(X) if dot(x,y)%p==0) for x in X]
        assert all(x.bit_count()==K for x in masks)
        for x,y in combinations(masks,2):
            assert (x&y).bit_count()==lam; total+=1
        X=list(product(range(p),repeat=d))
        Y=[(a,b) for a in projective(p,d) for b in range(p)]
        masks=[sum(1<<j for j,(a,b) in enumerate(Y) if dot(x,a)%p==b) for x in X]
        assert all(x.bit_count()==K for x in masks)
        assert all(sum(dot(x,a)%p==b for x in X)==p**(d-1) for a,b in Y)
        for x,y in combinations(masks,2):
            assert (x&y).bit_count()==lam; total+=1
    print(f'Projective and affine design identities: {total:,} common-incidence counts')


def gadget(r):
    E=[tuple(int(i==j) for i in range(r)) for j in range(r)]
    S=list(product((-1,1),repeat=r))
    w=[1<<i for i in range(r)]; den=1<<(r+1)
    C=[tuple(den*a+b for a,b in zip(x,w)) for x in E+S]
    return E+S,C,S

def test_gadgets():
    total=0
    for r in range(1,9):
        A,B,S=gadget(r)
        for i,x in enumerate(S):
            assert tuple(sign(dot(A[r+i],b)) for b in B[:r])==x
            assert tuple(sign(dot(a,B[r+i])) for a in A[:r])==x
        for a,b in product(A,B):
            assert dot(a,b)!=0; total+=1
    # Full localization on a nonuniform 2x2 grid with local sign-ranks 1,2,3,2.
    R=[[1,2],[3,2]]
    gs=[[gadget(r) for r in row] for row in R]
    U=[(i,list(fs)) for i in range(2) for fs in product(*(g[0] for g in gs[i]))]
    V=[(j,list(fs)) for j in range(2) for fs in product(*(gs[i][j][1] for i in range(2)))]
    A,B,D=glue(U,V,2,2)
    assert D==1+3+2
    for a,b in product(range(len(U)),range(len(V))):
        i,us=U[a]; j,vs=V[b]
        assert sign(glued_dot(A[a],B[b]))==sign(dot(us[j],vs[i]))
    print(f'Shattering gadgets: {total:,} nonzero evaluations; heterogeneous grid: {len(U)*len(V):,} glued signs')


def layer(a,b):
    h=min(max(a),max(b))
    return sum(sum(x>=t for x in a)+sum(y>=t for y in b)-1 for t in range(1,h+1))

def removal(a,b):
    if len(a)==1: return sum(min(a[0],y) for y in b)
    if len(b)==1: return sum(min(x,b[0]) for x in a)
    if min(a)<=min(b):
        i=a.index(min(a)); return a[i]+removal(a[:i]+a[i+1:],b)
    j=b.index(min(b)); return b[j]+removal(a,b[:j]+b[j+1:])

def test_layers():
    total=0
    for m,n in product(range(1,5),repeat=2):
        for _ in range(100):
            a=sorted(RNG.choices(range(1,9),k=m)); b=sorted(RNG.choices(range(1,9),k=n))
            D=defaultdict(int)
            for i,j in product(range(m),range(n)): D[i+j]=max(D[i+j],min(a[i],b[j]))
            closed=sum(min(x,max(b)) for x in a)+sum(min(y,max(a)) for y in b)-min(max(a),max(b))
            assert sum(D.values())==layer(a,b)==removal(a,b)==closed
            total+=1
    print(f'Nested budget law: {total:,} diagonal/layer/removal/closed-form comparisons')


def poly_mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): out[i+j]+=x*y
    return out

def test_extensions():
    total=0
    for e in range(2,81):
        h=e//2
        A=[i for i in range(h) if i%2==0]
        B=[j for j in range(h) if j%4 in (0,1)]
        c=(h+3)//4
        pairs=[[(i,j) for i,j in product(A,B) if i+j==l] for l in range(e)]
        assert max(map(len,pairs))<=c
        assert min(len(A),len(B))>=e/4-1
        assert c<=e/8+1
        assert max(i+j for i,j in product(A,B))<e
        for p in (2,3,5,7):
            for _ in range(5):
                a=[0]*h; b=[0]*h
                for i in A:a[i]=RNG.randrange(p)
                for j in B:b[j]=RNG.randrange(p)
                prod=poly_mul(a,b)+[0]*(e-(2*h-1))
                assert all(prod[l]==sum(a[i]*b[j] for i,j in pairs[l]) for l in range(e))
                s=[RNG.randrange(p) for _ in range(e)]
                t=[(s[l]+prod[l])%p for l in range(e)]
                if RNG.randrange(2):
                    j=RNG.randrange(e)
                    t[j]=(t[j]+1)%p
                errors=[int((s[l]-t[l]+sum(a[i]*b[j] for i,j in pairs[l]))%p!=0) for l in range(e)]
                assert (1-2*sum(errors)>0)==all((s[l]-t[l]+prod[l])%p==0 for l in range(e))
                total+=1
    print(f'Extension-field sparse-coefficient construction: {total:,} exact polynomial tests')


def main():
    test_quartic(); test_gadgets(); test_layers(); test_designs(); test_geometry(); test_extensions()
    print('PASS: all deterministic finite checks completed.')
    print('Scope: checks validate constructions and arithmetic identities, not the spectral theorem,')
    print('asymptotic lower bounds, or global literature priority.')

if __name__=='__main__': main()
