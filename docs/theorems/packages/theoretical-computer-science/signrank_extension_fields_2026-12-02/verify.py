#!/usr/bin/env python3
"""Exact integer regression tests for the remainder and small-height proofs.

No third-party dependencies. No floating-point sign or rank computations.
The script verifies explicit factorizations, not minimal sign-rank.
"""
from itertools import product
from collections import defaultdict
from functools import lru_cache
from math import isqrt, prod
import json
import random
from pathlib import Path


def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)


def add(a, b, p, sign=1):
    return trim(((a[i] if i < len(a) else 0) + sign*(b[i] if i < len(b) else 0)) % p
                for i in range(max(len(a), len(b))))


def mul(a, b, p):
    if not a or not b:
        return ()
    c = [0] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] = (c[i+j] + x*y) % p
    return trim(c)


def rem(a, f, p):
    a = list(trim(a))
    d = len(f)-1
    assert d >= 1 and f[-1] == 1
    while len(a) >= len(f):
        c = a[-1]
        off = len(a)-len(f)
        for j, x in enumerate(f):
            a[off+j] = (a[off+j]-c*x) % p
        a = list(trim(a))
    return tuple(a)


def decode(n, p):
    a = []
    while n:
        n, d = divmod(n, p)
        a.append(d)
    return tuple(a)


def code(a, p):
    return sum(x*p**i for i,x in enumerate(a))


@lru_cache(None)
def monics(p, d):
    return tuple(tuple((j//p**i)%p for i in range(d))+(1,) for j in range(p**d))


@lru_cache(None)
def irreducibles(p, d):
    return tuple(f for f in monics(p,d)
                 if all(rem(f,g,p) for k in range(1,d//2+1) for g in monics(p,k)))


def auxiliary(p, e):
    m, Q = 1, p
    while Q < 2*e:
        m += 1
        Q *= p
    n = (e+m-1)//m
    fs = irreducibles(p,m)[:n]
    assert len(fs) == n and m*len(fs) >= e
    return fs


class Field:
    def __init__(self,p,f):
        self.p,self.f = p,f
        self.q = p**(len(f)-1)
        self.polys = [decode(i,p) for i in range(self.q)]
        self.addtab = [[code(add(a,b,p),p) for b in self.polys] for a in self.polys]
        self.multab = [[code(rem(mul(a,b,p),f,p),p) for b in self.polys] for a in self.polys]
        self.neg = [next(y for y in range(self.q) if self.addtab[x][y]==0) for x in range(self.q)]
        self.inv = [None]+[next(y for y in range(1,self.q) if self.multab[x][y]==1) for x in range(1,self.q)]

    def add(self,x,y): return self.addtab[x][y]
    def mul(self,x,y): return self.multab[x][y]
    def sub(self,x,y): return self.addtab[x][self.neg[y]]
    def dot(self,x,y):
        z=0
        for a,b in zip(x,y): z=self.add(z,self.mul(a,b))
        return z


class RemainderWitness:
    def __init__(self, F, fs):
        self.F = F
        self.aux = [Field(F.p,f) for f in fs]
        self.reductions = [[code(rem(a,f,F.p),F.p) for a in F.polys] for f in fs]
        self.R = 1+2*sum(K.q for K in self.aux)
        self.H = max(1+2*sum((K.q-1)**2 for K in self.aux),
                     max(4*(K.q-1) for K in self.aux),
                     max((K.q-1)**2 for K in self.aux), 2)

    def row(self,s,alpha):
        out={}
        start=1
        constant=1
        for K,red in zip(self.aux,self.reductions):
            u,a = red[s],red[alpha]
            constant -= 2*u*u
            out[start+2*a] = -2
            if u: out[start+2*a+1] = 4*u
            start += 2*K.q
        out[0] = constant
        assert start==self.R
        assert all(abs(v)<=self.H for v in out.values())
        return out

    def col(self,t,beta):
        out={0:1}
        start=1
        for K,red in zip(self.aux,self.reductions):
            t0,b = red[t],red[beta]
            for a in range(K.q):
                c = K.sub(t0,K.mul(a,b))
                if c:
                    out[start+2*a] = c*c
                    out[start+2*a+1] = c
            start+=2*K.q
        assert start==self.R
        assert all(abs(v)<=self.H for v in out.values())
        return out

    def penalty(self,s,t,alpha,beta):
        return 1-2*sum((red[s]-K.sub(red[t],K.mul(red[alpha],red[beta])))**2
                       for K,red in zip(self.aux,self.reductions))


def dot_sparse(x,y):
    return sum(a*y.get(i,0) for i,a in x.items())


def ceil_sqrt_ratio(p,d):
    x=isqrt(p//d)
    return x if d*x*x==p else x+1


def polynomial_test(p,e):
    fs=auxiliary(p,e)
    # Test *all* degree < e polynomials for small parameters.
    count=p**e
    polys=range(count) if count<=5000 else [0]+[random.Random(p*10000+e+i).randrange(count) for i in range(1000)]
    for n in polys:
        H=decode(n,p)
        assert (not n)==all(not rem(H,f,p) for f in fs)
    return len(polys)


def local_test(p,e):
    F=Field(p,irreducibles(p,e)[0]); fs=auxiliary(p,e)
    W=RemainderWitness(F,fs)
    a,b=(e+1)//2,(e+2)//2
    # Entire residual product range; exhaustive s,t if small, otherwise fixed random pairs.
    rng=random.Random(p*100+e)
    num=0
    for alpha,beta in product(range(p**a),range(p**b)):
        ab=mul(decode(alpha,p),decode(beta,p),p)
        assert len(ab)<=e and code(ab,p)==F.mul(alpha,beta)
        if F.q<=9:
            pairs=product(range(F.q),repeat=2)
        else:
            # Include incidence and a deliberately nonincident neighbor.
            pairs=[]
            for _ in range(12):
                s=rng.randrange(F.q)
                t=F.add(s,F.mul(alpha,beta))
                pairs.extend([(s,t),(s,F.add(t,1)),(s,rng.randrange(F.q))])
        for s,t in pairs:
            expected=(F.add(s,F.mul(alpha,beta))==t)
            value=dot_sparse(W.row(s,alpha),W.col(t,beta))
            assert value==W.penalty(s,t,alpha,beta)
            assert (value==1 if expected else value<=-1)
            num+=1
    return {'p':p,'e':e,'q':F.q,'moduli':[list(f) for f in fs],
            'local_rank_bound':W.R,'checked_equations':num}


def projective_vectors(F,k,normal=False):
    n=2*k+1
    # Point normalization prioritizes its first k coordinates. Hyperplane
    # normalization prioritizes its final k coordinates, then all others.
    order=list(range(n)) if not normal else list(range(k+1,n))+list(range(k+1))
    for x in product(range(F.q),repeat=n):
        first=next((x[i] for i in order if x[i]),0)
        if first==1: yield x


def full_projective_test(p,e,k,full=True):
    F=Field(p,irreducibles(p,e)[0]); fs=auxiliary(p,e)
    W=RemainderWitness(F,fs)
    a,b=(e+1)//2,(e+2)//2
    ra,rb=p**a,p**b
    rows=list(projective_vectors(F,k)); cols=list(projective_vectors(F,k,True))
    rg=defaultdict(list); cg=defaultdict(list)
    for x in rows: rg[(x[:k],(x[k]//ra)*ra)].append(x)
    for y in cols: cg[(y[k+1:],(y[k]//rb)*rb)].append(y)
    rkeys=sorted(rg); ckeys=sorted(cg)
    M,N=len(rkeys),len(ckeys)
    # Exact integer localization, after multiplying by B^(M+N)^2.
    B=isqrt(1+2*W.R*W.H**2)+1
    assert B*B>1+2*W.R*W.H**2
    exp=(M+N)**2
    powers={i:B**(exp-i) for i in range(exp+1)}
    U,V={},{}
    for i,(A,xi0) in enumerate(rkeys):
        for x in rg[(A,xi0)]:
            alpha=x[k]%ra
            ux={}
            for j,(V0,eta0) in enumerate(ckeys):
                s=F.add(F.add(F.dot(x[k+1:],V0),F.mul(eta0,alpha)),F.mul(xi0,eta0))
                off=(i+j)*W.R
                w=powers[(j-i)**2] # h-2i = j-i
                ux.update({off+c:w*z for c,z in W.row(s,alpha).items()})
            U[x]=ux
    for j,(V0,eta0) in enumerate(ckeys):
        for y in cg[(V0,eta0)]:
            beta=y[k]%rb
            vy={}
            for i,(A,xi0) in enumerate(rkeys):
                t=F.neg[F.add(F.dot(A,y[:k]),F.mul(xi0,beta))]
                off=(i+j)*W.R
                w=powers[(i-j)**2] # h-2j = i-j
                vy.update({off+c:w*z for c,z in W.col(t,beta).items()})
            V[y]=vy
    dim=(M+N-1)*W.R
    assert all(max(x)<dim for x in U.values())
    assert all(max(x)<dim for x in V.values())
    assert len(rows)==len(cols)==(F.q**(2*k+1)-1)//(F.q-1)
    if full:
        pairs=product(rows,cols)
    else:
        rng=random.Random(100*p+e+k)
        pairs=((rng.choice(rows),rng.choice(cols)) for _ in range(20000))
    checked=pos=0
    for x,y in pairs:
        expected=(F.dot(x,y)==0)
        actual=dot_sparse(U[x],V[y])
        assert actual!=0 and (actual>0)==expected, (p,e,k,x,y)
        checked+=1
        pos+=expected
    if full:
        assert pos==len(rows)*(F.q**(2*k)-1)//(F.q-1)
    return {'p':p,'e':e,'k':k,'q':F.q,'matrix_order':len(rows),
            'row_groups':M,'column_groups':N,'factor_dimension':dim,
            'checked_entries':checked,'positive_entries':pos,'exhaustive':full,
            'maximum_coordinate_bits':max(abs(v).bit_length() for D in (U,V) for u in D.values() for v in u.values())}


def irreducible_count(p,e):
    counts=[0]*(e+1)
    for d in range(1,e+1):
        counts[d]=(p**d-sum(j*counts[j] for j in range(1,d) if d%j==0))//d
        assert p**d//2 <= d*counts[d] <= p**d
    return counts


def optimal_nu(p,e):
    """Bounded knapsack; optimal solution need not use degrees above e."""
    counts=irreducible_count(p,e)
    dp=[0]+[None]*e
    for d in range(1,e+1):
        # More than ceil(e/d) irreducibles of degree d are never useful.
        for _ in range(min(counts[d],(e+d-1)//d)):
            ndp=dp.copy()
            for j,v in enumerate(dp):
                if v is not None:
                    nj=min(e,j+d); nv=v+p**d
                    if ndp[nj] is None or nv<ndp[nj]: ndp[nj]=nv
            dp=ndp
    return dp[e]


def signed_height_test(p,a):
    assert pow(a%p,(p-1)//2,p)==p-1
    L0,L1=ceil_sqrt_ratio(p,2),ceil_sqrt_ratio(p,2*abs(a))
    rng=random.Random(p+1000*a)
    checked=0
    for x,u,y,v in product(range(L0),range(L0),range(L1),range(L1)):
        c0=x*u+a*y*v; c1=x*v+y*u
        assert abs(c0)<p and abs(c1)<p
        for c in (c0,c1):
            for s,t in [(0,0),(0,p-1),(p-1,0),(p-1,p-1)]+[(rng.randrange(p),rng.randrange(p)) for _ in range(12)]:
                D=s-t+c
                assert -2*p<D<2*p
                penalty=(D*(D-p)*(D+p))**2
                assert (penalty==0)==(D%p==0)
                assert penalty>=0
                checked+=1
    return {'p':p,'a':a,'L0':L0,'L1':L1,'checked_scalar_penalties':checked}


def main():
    small=[(2,1),(2,2),(2,3),(2,4),(2,5),(3,1),(3,2),(3,3),(5,1),(5,2),(7,1)]
    costs=[]
    for p in (2,3,5,7):
        for e in (1,2,3,4,8,16,32,64,128):
            fs=auxiliary(p,e)
            m=len(fs[0])-1
            I=irreducibles(p,m)
            assert 2*m*len(I)>=p**m
            assert len(I)==irreducible_count(p,m)[m]
            upper=len(fs)*p**m
            exact=optimal_nu(p,e)
            assert exact<=upper
            costs.append({'p':p,'e':e,'auxiliary_degree':m,'moduli_used':len(fs),'cost_upper':upper,'nu_exact':exact})
    zero=[{'p':p,'e':e,'polynomials_checked':polynomial_test(p,e)} for p,e in small+[(2,10),(2,20),(3,12)]]
    local=[local_test(p,e) for p,e in small]
    full=[full_projective_test(p,e,k,all_entries) for p,e,k,all_entries in [
        (2,1,1,True),(2,2,1,True),(2,3,1,True),(3,1,1,True),(3,2,1,True),
        (2,1,2,True),(2,2,2,True),(2,4,1,True)]]
    signed=[]
    for p in (3,5,7,11,13,17,19,23,29,31,43,59,101):
        a=next(x for x in range(1,p) if pow(x,(p-1)//2,p)==p-1)
        signed.append(signed_height_test(p,a))
        if p%4==3: signed.append(signed_height_test(p,-1))
    report={'status':'PASS','method':'exact integer / polynomial arithmetic; no numerical sign-rank minimization',
            'auxiliary_cost_checks':costs,'polynomial_zero_checks':zero,
            'local_witness_checks':local,'full_projective_checks':full,'signed_height_checks':signed,
            'totals':{'cost_instances':len(costs),'polynomial_zero_tests':sum(x['polynomials_checked'] for x in zero),
                      'local_equations':sum(x['checked_equations'] for x in local),
                      'global_sign_entries':sum(x['checked_entries'] for x in full),
                      'signed_scalar_penalties':sum(x['checked_scalar_penalties'] for x in signed)}}
    out=Path(__file__).with_name('verification.json')
    out.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report['totals'],indent=2))
    print('PASS: all exact regression checks completed.')

if __name__=='__main__': main()
