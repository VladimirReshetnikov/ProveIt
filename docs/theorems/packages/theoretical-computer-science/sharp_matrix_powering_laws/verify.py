#!/usr/bin/env python3
"""Exact finite checks; no claimed asymptotic kernel is implemented."""
from fractions import Fraction as Q
from math import comb
from random import Random

# Elements of Z[e,f]/(e^2,f^2), indexed by 0,e,f,ef.
Z=(0,0,0,0); ONE=(1,0,0,0)
def j(x): return (x,0,0,0)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def mul(a,b):
    out=[0]*4
    for i,x in enumerate(a):
        for l,y in enumerate(b):
            if not i&l: out[i|l]+=x*y
    return tuple(out)
def eye(n): return [[ONE if i==l else Z for l in range(n)] for i in range(n)]
def zeros(n,m): return [[Z for _ in range(m)] for _ in range(n)]
def tr(a): return list(map(list,zip(*a)))
def mm(a,b):
    assert len(a[0])==len(b)
    out=zeros(len(a),len(b[0]))
    for i in range(len(a)):
        for p in range(len(b)):
            for l in range(len(b[0])): out[i][l]=add(out[i][l],mul(a[i][p],b[p][l]))
    return out
def madd(a,b): return [[add(x,y) for x,y in zip(ar,br)] for ar,br in zip(a,b)]
def scale(a,c): return [[mul(x,j(c)) for x in row] for row in a]
def mpow(a,k):
    out=eye(len(a))
    while k:
        if k&1: out=mm(out,a)
        k//=2
        if k: a=mm(a,a)
    return out
def hmat(b,lam,k):
    out=zeros(len(b),len(b)); p=eye(len(b))
    for d in range(1,k+1):
        out=madd(out,scale(p,comb(k,d)*lam**(k-d)))
        p=mm(p,b)
    return out
def plain(a): return [[j(x) for x in row] for row in a]
def mixed(a,i,l,n,m): return [[a[ii][jj][3] for jj in range(l,l+m)] for ii in range(i,i+n)]
def intmm(a,b): return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def randmat(rng,n,m): return [[rng.randint(-3,3) for _ in range(m)] for _ in range(n)]
def scaleplain(a,c): return [[x*c for x in row] for row in a]

def verify_jets():
    rng=Random(20261202); tests=0
    for _ in range(30):
        m=rng.randint(1,3); q=rng.randint(1,3); extra=rng.randint(0,2); k=rng.randint(2,8); lam=rng.randint(0,3)
        n=2*m+q+extra; r=q+extra
        x=randmat(rng,m,q); y=randmat(rng,q,m)
        h1=(lam+1)**k-lam**k
        for gram in (False,True):
            u=zeros(n,r); v=zeros(r,n)
            for i in range(m):
                for a in range(q): u[i][a]=(0,x[i][a],0,0)
            for a in range(q):
                u[m+a][a]=ONE; v[a][m+a]=ONE
                for l in range(m):
                    v[a][m+q+l]=(0,0,y[a][l],0)
                    if gram: u[m+q+l][a]=(0,0,y[a][l],0)
            if gram: v=tr(u)
            b=mm(v,u); w=mm(u,hmat(b,lam,k))
            dense=madd(scale(eye(n),lam**k),mm(w,v))
            direct=mpow(madd(scale(eye(n),lam),mm(u,v)),k)
            assert dense==direct
            assert mixed(dense,0,m+q,m,m)==scaleplain(intmm(x,y),h1)
            tests+=2
        # Compressed gadget: two groups of q columns, extra inactive columns.
        n=m+2*q+extra; r=2*q+extra
        y=randmat(rng,q,q)
        hprime=sum((d-1)*comb(k,d)*lam**(k-d) for d in range(2,k+1))
        for gram in (False,True):
            u=zeros(n,r); v=zeros(r,n)
            for i in range(m):
                for a in range(q): u[i][a]=(0,x[i][a],0,0)
            for a in range(2*q): u[m+a][a]=ONE; v[a][m+a]=ONE
            for a in range(q):
                for l in range(q):
                    if gram: u[m+a][q+l]=(0,0,y[a][l],0)
                    else: v[a][m+q+l]=(0,0,y[a][l],0)
            if gram: v=tr(u)
            w=mm(u,hmat(mm(v,u),lam,k))
            assert mixed(w,0,q,m,q)==scaleplain(intmm(x,y),hprime)
            assert madd(scale(eye(n),lam**k),mm(w,v))==mpow(madd(scale(eye(n),lam),mm(u,v)),k)
            tests+=2
        # Ordinary dense power gadget, both general and symmetric.
        n=3*m+extra; x2=randmat(rng,m,m); y2=randmat(rng,m,m)
        for symmetric in (False,True):
            a=eye(n)
            for i in range(m):
                for l in range(m):
                    a[i][m+l]=(0,x2[i][l],0,0); a[m+i][2*m+l]=(0,0,y2[i][l],0)
                    if symmetric:
                        a[m+l][i]=(0,x2[i][l],0,0); a[2*m+l][m+i]=(0,0,y2[i][l],0)
            assert mixed(mpow(a,k),0,2*m,m,m)==scaleplain(intmm(x2,y2),comb(k,2))
            tests+=1
    print(f'Mixed-jet and reconstruction identities: {tests} exact checks passed.')

# Elementary reference polynomial arithmetic (ascending coefficients, monic moduli).
def trim(p):
    while len(p)>1 and p[-1]==0:p.pop()
    return p
def pmul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for l,y in enumerate(b): c[i+l]+=x*y
    return trim(c)
def rem(a,f):
    assert f[-1]==1
    a=trim(a[:]); d=len(f)-1
    while len(a)>d:
        l=len(a)-len(f); c=a[-1]
        for i,x in enumerate(f):a[l+i]-=c*x
        trim(a)
    return a
def powmod(a,k,f):
    out=[1]; a=rem(a,f)
    while k:
        if k&1: out=rem(pmul(out,a),f)
        k//=2
        if k:a=rem(pmul(a,a),f)
    return out
def companion(f):
    d=len(f)-1; a=zeros(d,d)
    for i in range(d-1): a[i+1][i]=ONE
    for i in range(d): a[i][-1]=j(-f[i])
    return a
def verify_core():
    rng=Random(271828); tests=0
    for _ in range(100):
        d=rng.randint(1,6); k=rng.randint(2,24); lam=rng.randint(0,4)
        f=[rng.randint(-3,3) for _ in range(d)]+[1]
        s=powmod([lam,1],k,[0]+f); assert s[0]==lam**k
        p=s[1:] or [0]
        assert trim(p[:])==rem([comb(k,l)*lam**(k-l) for l in range(1,k+1)],f)
        result=zeros(d,d); col=p[:]
        for l in range(d):
            for i,x in enumerate(col):result[i][l]=j(x)
            col=rem([0]+col,f)
        assert result==hmat(companion(f),lam,k)
        tests+=2
    print(f'Monic modular powering and companion assembly: {tests} exact checks passed.')

def omega(*a):
    x,y,z=sorted(a,reverse=True)
    return x+y+(max(0,(x+y)*z-x*y)**2/(4*x*y*z) if z else 0)
def D(a): return Q(2) if a<=Q(1,2) else 1+a+1/(4*a)
def C(a): return 1+a+a*a/4
def verify_exponents():
    for i in range(1001):
        a=Q(i,1000)
        assert D(a)==omega(Q(1),a,Q(1))
        assert C(a)==omega(Q(1),a,a)
        assert D(a)>=C(a)>=Q(9,4)*a
        assert (D(a)>C(a))==(a<1)
    print('Exponent identities, ordering, and compression gap: 1001 exact rational samples passed.')

if __name__=='__main__':
    verify_jets(); verify_core(); verify_exponents()
    print('All finite reference checks passed. This does not verify the imported exponent theorem, asymptotic bounds, or proof-assistant formalization.')
