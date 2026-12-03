#!/usr/bin/env python3
"""Exact finite checks and a reference implementation (standard library only).
The modular algorithm uses coefficient expansion and ranked binomial transforms.
The cross-characteristic checker uses elementary dense matrices, not fast MM.
"""
from itertools import product
from math import comb, factorial, prod
from random import Random
import json
from pathlib import Path


def grid(p,n): return list(product(range(p),repeat=n))
def add(u,v,p): return tuple((a+b)%p for a,b in zip(u,v))
def dot(u,v,p): return sum(a*b for a,b in zip(u,v))%p
def mval(u,a,p): return prod(pow(x,j,p) for x,j in zip(u,a))%p

def axis_transform(a,p,n,axes,coeff,mod):
    """Scalar tables; rank-polynomial tables use the same operation componentwise."""
    a=dict(a)
    for i in axes:
        out={}
        for x in grid(p,n):
            out[x]=sum(coeff(x[i],j)*a[x[:i]+(j,)+x[i+1:]] for j in range(p))%mod
        a=out
    return a

def basis(a,p,n,axes,inverse=False):
    # a monomial (1+T)^j has coefficient binom(j,i) of T^i.
    def c(i,j): return (comb(j,i)*((-1)**(j-i) if inverse else 1)) if i<=j else 0
    return axis_transform(a,p,n,axes,c,p)

def truncated(a,b,p,n):
    """Multiply in F_p[T_1,...,T_n]/(T_i^p) by ranked binomial zeta."""
    xs=grid(p,n); D=(p-1)*n
    fac={x:prod(factorial(i) for i in x)%p for x in xs}
    def ranked(f):
        r={x:[0]*(D+1) for x in xs}
        for x in xs: r[x][sum(x)]=f[x]*fac[x]%p
        for i in range(n):
            out={}
            for x in xs:
                h=[0]*(D+1)
                for j in range(x[i]+1):
                    c=comb(x[i],j); q=r[x[:i]+(j,)+x[i+1:]]
                    for t in range(D+1): h[t]=(h[t]+c*q[t])%p
                out[x]=h
            r=out
        return r
    A=ranked(a); B=ranked(b); C={}
    for x in xs:
        h=[0]*(D+1)
        for i in range(D+1):
            if A[x][i]:
                for j in range(D+1-i): h[i+j]=(h[i+j]+A[x][i]*B[x][j])%p
        C[x]=h
    for i in range(n):
        out={}
        for x in xs:
            h=[0]*(D+1)
            for j in range(x[i]+1):
                c=(-1)**(x[i]-j)*comb(x[i],j); q=C[x[:i]+(j,)+x[i+1:]]
                for t in range(D+1): h[t]=(h[t]+c*q[t])%p
            out[x]=h
        C=out
    return {x:C[x][sum(x)]*pow(fac[x],-1,p)%p for x in xs}

def truncated_naive(a,b,p,n):
    out=dict.fromkeys(grid(p,n),0)
    for x,v in a.items():
        for y,w in b.items():
            z=tuple(i+j for i,j in zip(x,y))
            if all(t<p for t in z):out[z]=(out[z]+v*w)%p
    return out

class Group:
    def __init__(self,p,d,k,C,T):
        self.p,self.d,self.k,self.C,self.T=p,d,k,C,T
        self.V,self.Z,self.G=grid(p,d),grid(p,k),grid(p,d+k)
        self.e=(0,)*(d+k)
    def cocycle(self,u,v):
        p,d,k=self.p,self.d,self.k
        return tuple((sum(u[i]*v[j]*self.C[i,j][l] for i in range(d) for j in range(i))+
                      sum(((u[i]+v[i])//p)*self.T[i][l] for i in range(d)))%p for l in range(k))
    def mul(self,x,y):
        p,d=self.p,self.d
        u,v=x[:d],y[:d]; z=add(add(x[d:],y[d:],p),self.cocycle(u,v),p)
        return add(u,v,p)+z
    def power(self,x,n):
        a=self.e
        for _ in range(n):a=self.mul(a,x)
        return a
    def conv(self,a,b,q):
        out=dict.fromkeys(self.G,0)
        for x,v in a.items():
            if v:
                for y,w in b.items():
                    if w:
                        z=self.mul(x,y);out[z]=(out[z]+v*w)%q
        return out
    def form(self,lam,u,v):
        return (dot(lam,self.cocycle(u,v),self.p)-dot(lam,self.cocycle(v,u),self.p))%self.p

def polyadd(a,b,p,scale=1):
    c=a.copy()
    for k,v in b.items():c[k]=(c.get(k,0)+scale*v)%p
    return {k:v for k,v in c.items() if v}
def polymul(a,b,p):
    c={}
    for x,v in a.items():
        for y,w in b.items():
            z=tuple(0 if i+j==0 else 1+(i+j-1)%(p-1) for i,j in zip(x,y))
            c[z]=(c.get(z,0)+v*w)%p
    return {k:v for k,v in c.items() if v}

def univar_carry(p,v):
    # Interpolate carry using delta_a(U)=1-(U-a)^(p-1).
    co=[0]*p
    for a in range(p-v,p):
        co[0]+=1
        for j in range(p):co[j]-=comb(p-1,j)*(-a)**(p-1-j)
    return [x%p for x in co]

def central_coeffs(g,v):
    p,d,k=g.p,g.d,g.k; zero=(0,)*d
    table={():{zero:1}}
    for l in range(k):
        b={}
        for i in range(d):
            a=tuple(int(j==i) for j in range(d))
            b=polyadd(b,{a:sum(v[j]*g.C[i,j][l] for j in range(i))%p},p)
            for j,c in enumerate(univar_carry(p,v[i])):
                a=tuple(j*int(t==i) for t in range(d))
                b=polyadd(b,{a:c*g.T[i][l]},p)
        out={}
        for beta,P in table.items():
            out[beta+(0,)]=P
            for r in range(1,p):
                P=polymul(P,polyadd(b,{zero:-(r-1)},p),p)
                P={a:c*pow(r,-1,p)%p for a,c in P.items()}
                out[beta+(r,)]=P
        table=out
    return table

def fast_mod(g,f,h,check_coeffs=False):
    p,d,k=g.p,g.d,g.k; n=d+k
    F=basis(f,p,n,range(d,n)); H=basis(h,p,n,range(d,n))
    tables={v:central_coeffs(g,v) for v in g.V}
    delta=1 if p==2 or all(not any(t) for t in g.T) else p-1
    cutoff=(p-1)*delta*k
    alphas=sorted({a for T in tables.values() for P in T.values() for a in P})
    assert all(sum(a)<=cutoff for a in alphas)
    if check_coeffs:
        for v in g.V:
            for u in g.V:
                b=g.cocycle(u,v)
                for beta,P in tables[v].items():
                    actual=sum(c*mval(u,a,p) for a,c in P.items())%p
                    want=prod(comb(x,j) if j<=x else 0 for x,j in zip(b,beta))%p
                    assert actual==want,(u,v,beta,actual,want)
    ans=dict.fromkeys(g.G,0)
    for a in alphas:
        A={u+w:mval(u,a,p)*F[u+w]%p for u in g.V for w in g.Z}; B={}
        for v in g.V:
            C={w:tables[v][w].get(a,0) for w in g.Z}
            J=truncated(C,{w:H[v+w] for w in g.Z},p,k)
            B.update({v+w:c for w,c in J.items()})
        At=basis(A,p,n,range(d)); Bt=basis(B,p,n,range(d))
        result=basis(truncated(At,Bt,p,n),p,n,range(d),True)
        ans={x:(ans[x]+result[x])%p for x in g.G}
    return basis(ans,p,n,range(d,n),True),len(alphas)

def random_group(rng,p,d,k,carry):
    return Group(p,d,k,{(i,j):tuple(rng.randrange(p) for _ in range(k)) for i in range(d) for j in range(i)},
        [tuple(rng.randrange(p) if carry else 0 for _ in range(k)) for i in range(d)])

def heisenberg(p,r):
    d=2*r
    return Group(p,d,1,{(i,j):(int(i==r+j and j<r),) for i in range(d) for j in range(i)},[(0,)]*d)

def symplectic(g,lam):
    p,d=g.p,g.d; remaining=[tuple(int(i==j) for i in range(d)) for j in range(d)]
    pairs=[]
    while True:
        pair=next(((i,j) for i in range(len(remaining)) for j in range(i+1,len(remaining)) if g.form(lam,remaining[i],remaining[j])),None)
        if pair is None:break
        i,j=pair; a,b=remaining[i],remaining[j]; c=pow(g.form(lam,a,b),-1,p); b=tuple(c*x%p for x in b)
        others=[]
        for t,x in enumerate(remaining):
            if t not in pair:
                h=g.form(lam,x,b); l=g.form(lam,x,a)
                others.append(tuple((xx-h*aa+l*bb)%p for xx,aa,bb in zip(x,a,b)))
        pairs.extend((a,b));remaining=others
    return pairs+remaining,len(pairs)//2

def mm(A,B,q):
    n=len(A);return [[sum(A[i][k]*B[k][j] for k in range(n))%q for j in range(n)] for i in range(n)]

def rank_mod(a,q):
    a=[r.copy() for r in a];m=len(a);n=len(a[0]) if m else 0;r=0
    for j in range(n):
        k=next((k for k in range(r,m) if a[k][j]%q),None)
        if k is None:continue
        a[k],a[r]=a[r],a[k];c=pow(a[r][j]%q,-1,q);a[r]=[x*c%q for x in a[r]]
        for k in range(r+1,m):
            c=a[k][j]%q
            if c:a[k]=[(x-c*y)%q for x,y in zip(a[k],a[r])]
        r+=1
        if r==m:break
    return r

def nonmodular_check(g,f,h,q):
    """Construct every Wedderburn block via rescaled symplectic lifts.
    Compare block products with independently computed group convolution;
    check linear isomorphism by explicit finite-field rank."""
    p,d,k=g.p,g.d,g.k; eta=next(x for x in range(1,q) if pow(x,p*p,q)==1 and pow(x,p,q)!=1); zeta=pow(eta,p,q)
    fh=g.conv(f,h,q); columns={x:[] for x in g.G}; hist={}
    for lam in g.Z:
        bs,r=symplectic(g,lam);hist[r]=hist.get(r,0)+1
        M=[[g.form(lam,a,b) for b in bs] for a in bs]
        assert rank_mod(M,p)==2*r
        for i in range(d):
            for j in range(d):
                expected=(1 if i<2*r and i%2==0 and j==i+1 else -1 if j<2*r and j%2==0 and i==j+1 else 0)%p
                assert M[i][j]==expected
        lifts=[v+(0,)*k for v in bs]
        roots=[pow(eta,dot(lam,g.power(x,p)[d:],p),q) for x in lifts]
        new={}
        for t in g.V:
            x=g.e
            for y,a in zip(lifts,t):x=g.mul(x,g.power(y,a))
            assert x[:d] not in new
            new[x[:d]]=(t,x[d:])
        inds=grid(p,r); m=len(inds); idx={x:i for i,x in enumerate(inds)}
        for nu in grid(p,d-2*r):
            # Sparse representation of each group basis vector as a monomial matrix.
            def rep(x):
                t,w0=new[x[:d]]; a=t[:2*r:2]; b=t[1:2*r:2]
                phase=prod(pow(c,j,q) for c,j in zip(roots,t))%q
                phase=phase*pow(zeta,(dot(lam,tuple((u-v)%p for u,v in zip(x[d:],w0)),p)+dot(nu,t[2*r:],p))%p,q)%q
                return [(idx[add(s,a,p)],j,phase*pow(zeta,(-dot(b,s,p))%p,q)%q) for j,s in enumerate(inds)]
            mats=[[[0]*m for _ in range(m)] for _ in range(3)]
            for x in g.G:
                flat=[0]*(m*m)
                for i,j,c in rep(x):
                    flat[i*m+j]=c
                    for B,vec in zip(mats,(f,h,fh)):B[i][j]=(B[i][j]+vec[x]*c)%q
                columns[x].extend(flat)
            assert mm(mats[0],mats[1],q)==mats[2]
    assert all(len(c)==len(g.G) for c in columns.values())
    assert rank_mod(list(columns.values()),q)==len(g.G)
    assert sum(count*p**d for count in hist.values())==len(g.G)
    return hist

def inverse_check(g,a):
    p=g.p; N=len(g.G); aug=sum(a.values())%p
    if not aug:a=a.copy();a[g.e]=(a[g.e]+1)%p;aug=1
    e=dict.fromkeys(g.G,0);e[g.e]=1
    u={x:(e[x]-a[x]*pow(aug,-1,p))%p for x in g.G}
    b=e.copy(); length=1; L=((p-1)*g.d+1)*((p-1)*g.k+1)
    while length<L:
        b=g.conv(b,{x:(e[x]+u[x])%p for x in g.G},p)
        u=g.conv(u,u,p);length*=2
    assert not any(u.values()) or L==1 and not any(u.values())
    b={x:v*pow(aug,-1,p)%p for x,v in b.items()}
    assert g.conv(a,b,p)==e==g.conv(b,a,p)


def main():
    rng=Random(20261202); data={"seed":20261202,"truncated_product_cases":0,"group_cases":[],"inverse_cases":0}
    for p,n in [(2,0),(2,4),(2,6),(3,1),(3,3),(5,2)]:
        for _ in range(5):
            xs=grid(p,n);a={x:rng.randrange(p) for x in xs};b={x:rng.randrange(p) for x in xs}
            assert truncated(a,b,p,n)==truncated_naive(a,b,p,n);data['truncated_product_cases']+=1
            assert basis(basis(a,p,n,range(n)),p,n,range(n),True)==a
    cases=[heisenberg(2,1),heisenberg(2,2),heisenberg(3,1),heisenberg(5,1)]
    for p,d,k in [(2,0,2),(2,3,0),(2,3,2),(2,4,2),(3,2,1),(3,2,2),(3,3,1),(5,2,1)]:
        for carry in (False,True):cases.append(random_group(rng,p,d,k,carry))
    for g in cases:
        p,d,k=g.p,g.d,g.k;N=len(g.G);q={2:5,3:19,5:101}[p]
        for _ in range(40):
            x,y,z=(rng.choice(g.G) for i in range(3));assert g.mul(g.mul(x,y),z)==g.mul(x,g.mul(y,z))
        f={x:rng.randrange(p) for x in g.G};h={x:rng.randrange(p) for x in g.G}
        actual,m=fast_mod(g,f,h,True);assert actual==g.conv(f,h,p)
        inverse_check(g,f);data['inverse_cases']+=1
        F={x:rng.randrange(q) for x in g.G};H={x:rng.randrange(q) for x in g.G}
        hist=nonmodular_check(g,F,H,q)
        data['group_cases'].append(dict(p=p,d=d,k=k,N=N,carry=any(any(t) for t in g.T),monomials_used=m,central_character_rank_histogram=hist,nonmodular_test_field=q))
    assert 32**32 < 128*31**31  # 32 H_2(1/32) < 7, exact integer certificate
    data['entropy_bound_certificate']={'inequality':'32^32 < 128 * 31^31','status':'PASS'}
    data['status']='PASS';data['scope']='Exact finite identities only; no implementation or validation of imported matrix-multiplication exponent.'
    path=Path(__file__).resolve().parents[1]/'verification'/'checks.json';path.write_text(json.dumps(data,indent=2)+'\n')
    print(f"PASS: {data['truncated_product_cases']} truncated products; {len(cases)} groups (modular cocycle coefficients, convolution, nonmodular block isomorphisms); {data['inverse_cases']} inverses.")

if __name__=='__main__':main()
