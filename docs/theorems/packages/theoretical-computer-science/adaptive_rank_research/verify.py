#!/usr/bin/env python3
"""Finite, exact identity checks. No fast clique/Boolean-contraction backend."""
from fractions import Fraction as Q
from itertools import product
from math import prod, gcd, lcm
from random import Random
from collections import defaultdict

rng = Random(20261202)

def spins(q, w, edges):
    """Each edge (u,v,F,G) represents F G^T; both factors have same rank-label count."""
    return sum(prod(w[v][x[v]] for v in range(len(q))) *
               prod(sum(a*b for a,b in zip(F[x[u]],G[x[v]])) for u,v,F,G in edges)
               for x in product(*(range(i) for i in q)))

def rank_sum(q,w,edges):
    inc=[[] for _ in q]
    for e,(u,v,F,G) in enumerate(edges):
        inc[u].append((e,F));inc[v].append((e,G))
    return sum(prod(sum(w[v][x]*prod(F[x][j[e]] for e,F in inc[v])
                        for x in range(q[v])) for v in range(len(q)))
               for j in product(*(range(len(F[0])) for _,_,F,_ in edges)))

def hybrid(q,w,edges,H,mode):
    if not H: return rank_sum(q,w,edges)
    v,*rest=H
    inc=[]; keep=[]
    for u,z,F,G in edges:
        if u==v: inc.append((z,F,G))
        elif z==v: inc.append((u,G,F))
        else: keep.append((u,z,F,G))
    ans=0
    # Keep index of removed site with a unit scalar so index bookkeeping is simple.
    if mode(v,inc)=="spin":
        for x in range(q[v]):
            ww=[list(t) for t in w];ww[v]=[1]+[0]*(q[v]-1)
            for u,F,G in inc:
                ww[u]=[a*sum(b*c for b,c in zip(F[x],row)) for a,row in zip(ww[u],G)]
            ans+=w[v][x]*hybrid(q,ww,keep,rest,mode)
    else:
        for j in product(*(range(len(F[0])) for u,F,G in inc)):
            a=sum(w[v][x]*prod(F[x][t] for (u,F,G),t in zip(inc,j)) for x in range(q[v]))
            ww=[list(t) for t in w];ww[v]=[1]+[0]*(q[v]-1)
            for (u,F,G),t in zip(inc,j): ww[u]=[a*b[t] for a,b in zip(ww[u],G)]
            ans+=a*hybrid(q,ww,keep,rest,mode)
    return ans

def bits(r): return (r-1).bit_length()

def split_network(q,w,edges,Delta):
    """Bundle representation of Boolean wires; domains padded to powers of two."""
    inc=[[] for _ in q]; dims=[]
    for e,(u,v,F,G) in enumerate(edges):
        r=len(F[0]);dims.append(1<<bits(r));inc[u].append((e,F));inc[v].append((e,G))
    nodes=[]; added=0; splits=0
    for v,iv in enumerate(inc):
        dv=sum(bits(len(F[0])) for _,F in iv); D=bits(q[v]); c=Delta//2
        if dv<=Delta:
            def cb(a,iv=iv,v=v):
                if any(a[e]>=len(F[0]) for e,F in iv): return 0
                return sum(w[v][x]*prod(F[x][a[e]] for e,F in iv) for x in range(q[v]))
            nodes.append(([e for e,_ in iv],cb));continue
        assert D<=Delta//4
        chunks=[[]]; load=0
        for e,F in iv:
            b=bits(len(F[0])); assert 2*b<=c
            if load+b>c: chunks.append([]);load=0
            chunks[-1].append((e,F));load+=b
        joins=[]
        for _ in range(len(chunks)-1): joins.append(len(dims));dims.append(1<<D);added+=D
        splits+=1
        for i,ch in enumerate(chunks):
            js=joins[max(0,i-1):min(i+1,len(joins))]
            def cb(a,ch=ch,js=js,v=v,i=i):
                x=a[js[0]] if js else 0
                if x>=q[v] or any(a[j]!=x for j in js) or any(a[e]>=len(F[0]) for e,F in ch):return 0
                return (w[v][x] if i==0 else 1)*prod(F[x][a[e]] for e,F in ch)
            nodes.append(([e for e,_ in ch]+js,cb))
    s=sum(bits(len(F[0])) for _,_,F,_ in edges)
    assert added<=2*s
    assert all(sum(bits(dims[e]) for e in es)<=Delta for es,_ in nodes)
    assert all(sum(e in es for es,_ in nodes)==2 for e in range(len(dims)))
    ans=sum(prod(cb(a) for _,cb in nodes) for a in product(*(range(d) for d in dims)))
    return ans,splits

def random_net(n,qs,m):
    w=[[rng.randrange(-3,4) for _ in range(q)] for q in qs];edges=[]
    for _ in range(m):
        u,v=rng.sample(range(n),2);r=rng.randint(1,min(qs[u],qs[v],3))
        F=[[rng.randrange(-2,3) for _ in range(r)] for _ in range(qs[u])]
        G=[[rng.randrange(-2,3) for _ in range(r)] for _ in range(qs[v])]
        edges.append((u,v,F,G))
    return w,edges

def test_hybrid():
    for _ in range(100):
        q=[rng.randint(2,4) for _ in range(4)];w,e=random_net(4,q,5)
        z=spins(q,w,e);assert z==rank_sum(q,w,e)
        H=rng.sample(range(4),rng.randrange(1,4))
        for mode in [lambda v,inc:'spin',lambda v,inc:'label',lambda v,inc:'spin' if v%2 else 'label']:
            assert z==hybrid(q,w,e,H,mode)
    print('Hybrid conditioning: 100 networks, 300 branch comparisons (signed integers).')

def test_split():
    count=0
    # Repeated rank labels and deliberately invalid padded codes at r=3.
    for q0,r,Delta,num in [(2,2,4,5),(3,3,8,5),(4,3,8,5),(3,2,8,9)]:
        for _ in range(5):
            q=[q0]+[r]*num;w=[[rng.randrange(-2,3) for _ in range(x)] for x in q];e=[]
            for i in range(1,num+1):
                F=[[rng.randrange(-2,3) for j in range(r)] for x in range(q0)]
                G=[[rng.randrange(-2,3) for j in range(r)] for x in range(r)]
                e.append((0,i,F,G))
            z=spins(q,w,e);a,ns=split_network(q,w,e,Delta);assert a==z and ns>0
            count+=1
    print(f'Spin-copy splitting: {count} networks, including non-power-of-two domains and ranks.')

def potential(colors,edges,K,s):
    X=[0]*K;Y=defaultdict(int);m=len(edges)
    for u,v in edges:
        i,j=colors[u],colors[v];X[i]+=1;X[j]+=1
        if i!=j:Y[tuple(sorted((i,j)))]+=1
    return sum((Q(x)-Q(2*m,K))**2/Q(s,K)**2 for x in X)+sum((Q(Y[i,j])-Q(2*m,K*K))**2/Q(s,K*K)**2 for i in range(K) for j in range(i+1,K))

def test_balance():
    for _ in range(30):
        n=5;K=rng.choice([2,3]);edges=[tuple(rng.sample(range(n),2)) for _ in range(7)];s=len(edges)
        def ex(prefix):
            vals=[potential(prefix+p,edges,K,s) for p in product(range(K),repeat=n-len(prefix))]
            return sum(vals)/len(vals)
        old=ex(());deg=[sum(v in e for e in edges) for v in range(n)];d=max(deg)
        assert old<=Q(2*d*K*K+d*K**6,s)
        pref=()
        for _ in range(n):
            cand=[ex(pref+(i,)) for i in range(K)];assert sum(cand)/K==old
            i=min(range(K),key=lambda i:cand[i]);pref+=(i,);assert cand[i]<=old;old=cand[i]
        assert potential(pref,edges,K,s)==old
    print('Balancing: 30 exact finite conditional-expectation checks; small instances need not satisfy the asymptotic cutoff.')

def convolution(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

def crt(z,M,r,m):
    g=gcd(M,m);assert (r-z)%g==0
    k=m//g;t=0 if k==1 else ((r-z)//g*pow(M//g,-1,k))%k
    return (z+M*t)%lcm(M,m),lcm(M,m)

def test_digits():
    for _ in range(25):
        # Three sites on a triangle, arbitrary signed 20-bit values, eight assignments.
        ts=[[rng.randrange(-(1<<20),1<<20) for _ in range(4)] for _ in range(3)]
        rows=[[ts[0][2*a+b],ts[1][2*a+c],ts[2][2*b+c]] for a,b,c in product(range(2),repeat=3)]
        exact=sum(prod(row) for row in rows);H=3+sum(max(abs(x) for x in t).bit_length() for t in ts)+3
        z,M=0,1
        for m in range(2,2*H+3):
            b=bits(m);p=[0]*(3*(b-1)+1)
            for row in rows:
                a=[1]
                for x in row:a=convolution(a,[((x%m)>>j)&1 for j in range(b)])
                p=[x+y for x,y in zip(p,a)]
            assert max(p)<(1<<(3+3*b.bit_length()+2));r=sum(x<<i for i,x in enumerate(p))%m
            assert r==exact%m;z,M=crt(z,M,r,m)
            if M>2**(H+1):break
        assert (z if 2*z<M else z-M)==exact
    print('Digit-polynomial/CRT: 25 signed high-precision triangle contractions.')

def test_circuits():
    fs=[lambda a,b:a&b,lambda a,b:a|b,lambda a,b:a^b,lambda a,b:int(a==b)]
    count=0
    for f in fs:
        for g in fs:
            # two inputs; gate 2 uses both; gate 3 uses gate 2 and input 0.
            # all degrees <=3, output leaf yields single-state marginal.
            n=2;M=4+2+1;eps=Q(1,2**(n+(4*M-1).bit_length()+1));C=[[1-eps,eps],[eps,1-eps]]
            assert C[0][0]*C[1][1]-C[0][1]*C[1][0]>0
            S=list(product(range(2),repeat=3));mass=[Q(0),Q(0)]
            for x,y in product(range(2),repeat=2):
                for a,b,o in S:
                    p=Q(1,4)*C[x][a]*C[y][b]*(1-eps if o==f(a,b) else eps)
                    for c,d,t in S:
                        pp=p*C[o][c]*C[x][d]*(1-eps if t==g(c,d) else eps)
                        for out in range(2):mass[out]+=pp*C[t][out]
            assert sum(mass)==1
            exact=sum(g(f(x,y),x) for x,y in product(range(2),repeat=2))
            assert abs(4*mass[1]-exact)<Q(1,2)
            for f0 in (f,g):
                for x,y in product(range(2),repeat=2):
                    assert sum(C[x][a]*C[y][b]*(1-eps if o==f0(a,b) else eps) for a,b,o in S)==1
            count+=1
    print(f'Positive empty-core circuits: {count} exact normalizations, sink identities and one-state rounding checks.')

if __name__=='__main__':
    test_hybrid();test_split();test_balance();test_digits();test_circuits();print('All finite checks passed. Fast asymptotic backends were not executed.')
