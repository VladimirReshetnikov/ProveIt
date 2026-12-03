#!/usr/bin/env python3
"""Exact finite checks of identities in paper.tex; not a proof of asymptotics."""
from fractions import Fraction as F
from itertools import product, combinations
from collections import defaultdict
from math import prod, comb
import random

rng = random.Random(20261202)
checks = defaultdict(int)

def check(group, condition):
    assert condition, group
    checks[group] += 1

def bits(k):
    return list(product((0, 1), repeat=k))

def subsets(k):
    return [s for r in range(k+1) for s in combinations(range(k), r)]

def char(x, s):
    return (-1)**sum(x[i] for i in s)

def normalize(a):
    return tuple(F(x, sum(a)) for x in a)

def channel(p, q):
    assert len(p)==len(q) and sum(p)==sum(q)==1
    m = tuple((a+b)/2 for a,b in zip(p,q))
    h = tuple((a-b)/(a+b) if a+b else F(0) for a,b in zip(p,q))
    J = sum(a*b*b for a,b in zip(m,h))
    T = sum(a*b**3 for a,b in zip(m,h))
    return p,q,m,h,J,T

def make_symmetric(J):
    return channel((J,1-J,F(0)), (F(0),1-J,J))

def random_channel():
    while True:
        a=[rng.randrange(9) for _ in range(3)]
        b=[rng.randrange(9) for _ in range(3)]
        if sum(a) and sum(b):
            c=channel(normalize(a),normalize(b))
            if c[4]>0:
                return c

def check_product(cs):
    k=len(cs); xs=bits(k); ss=subsets(k)
    ys=list(product(*(range(len(c[0])) for c in cs)))
    M={y:prod(c[2][y[i]] for i,c in enumerate(cs)) for y in ys}
    hs={s:{y:prod(cs[i][3][y[i]] for i in s) for y in ys} for s in ss}
    lam={s:prod(cs[i][4] for i in s) for s in ss}
    # orthogonality of output score basis, and full conditional moments
    for s in ss:
        for t in ss:
            check('score orthogonality', sum(M[y]*hs[s][y]*hs[t][y] for y in ys)==(lam[s] if s==t else 0))
    P={x:{y:prod(c[x[i]][y[i]] for i,c in enumerate(cs)) for y in ys} for x in xs}
    for x in xs:
        for s in ss:
            check('conditional first moment',sum(P[x][y]*hs[s][y] for y in ys)==char(x,s)*lam[s])
            check('conditional second moment',sum(P[x][y]*hs[s][y]**2 for y in ys)==prod(cs[i][4]+(-1)**x[i]*cs[i][5] for i in s))
    # Arbitrary probability vector, exact output expansion, inverse estimator, and chi^2.
    pi=dict(zip(xs,normalize([rng.randrange(1,20) for _ in xs])))
    R={y:sum(pi[x]*P[x][y] for x in xs) for y in ys}
    a={s:sum(pi[x]*char(x,s) for x in xs) for s in ss}
    for y in ys:
        check('density expansion',R[y]==M[y]*sum(a[s]*hs[s][y] for s in ss))
    check('chi-squared spectral identity',sum((R[y]-M[y])**2/M[y] for y in ys if M[y])==sum(a[s]**2*lam[s] for s in ss if s))
    for s in ss:
        check('unbiased inverse',sum(R[y]*hs[s][y] for y in ys)/lam[s]==a[s])
    for x in xs:
        check('Walsh inversion',sum(a[s]*char(x,s) for s in ss)/len(xs)==pi[x])
    # Local upper bound with rational full-support perturbations.
    f={x: F(char(x,ss[-1]),4) for x in xs}
    Rlocal={y:sum((1+f[x])*P[x][y]/len(xs) for x in xs) for y in ys}
    for s in ss:
        second=sum(Rlocal[y]*hs[s][y]**2 for y in ys)/lam[s]**2
        check('local second moment bound',second<=F(3,2)/lam[s])
        if all(c[5]==0 for c in cs):
            check('symmetric global second moment',sum(R[y]*hs[s][y]**2 for y in ys)/lam[s]**2==1/lam[s])
    # Fixed-accuracy signs: enumerate all signs on at most 3 complementary bits.
    # Average squared Walsh coefficient must be 1/2^|C|.
    C=tuple(range(1,k)); Rset=(0,)
    cx=bits(len(C)); csub=subsets(len(C)); D=len(cx)
    if D<=8:
        avg=F(0)
        for g in product((-1,1),repeat=D):
            coeff={s:sum(F(g[j]*char(x,s),D) for j,x in enumerate(cx)) for s in csub}
            avg+=lam[Rset]*sum(v*v*prod(cs[C[i]][4] for i in s) for s,v in coeff.items())/2**D
        check('Boolean packing average energy',avg==lam[Rset]*prod((1+cs[i][4])/2 for i in C))

def check_buckets(Js):
    k=len(Js); ws=[prod(1/Js[i] for i in s) for s in subsets(k) if s]; W=max(ws); T=sum(ws)
    check('trace identity',T==prod(1+1/j for j in Js)-1)
    buckets=[[w for w in ws if W/F(2**(j+1))<w<=W/F(2**j)] for j in range(k)]
    buckets.append([w for w in ws if w==W/F(2**k)])
    check('dyadic retained mass',2*sum(sum(b) for b in buckets)>=T)
    check('dyadic packing mass',max(len(b)*min(b) for b in buckets if b)*4*(k+1)>=T)
    check('strong-noise trace bound (rational product)',T<=W*prod(1+j for j in Js))
    fixed=prod(max(1/j,4/(1+j)) for j in Js)
    candidates=[prod((1/Js[i] if i in s else 4/(1+Js[i])) for i in range(k)) for s in subsets(k) if s]
    check('fixed error optimization',2*max(candidates)>=fixed and max(candidates)<=fixed)

def trace_law(w,p):
    q=1-p; out=defaultdict(F)
    for mask in bits(len(w)):
        t=''.join(x for x,b in zip(w,mask) if b)
        out[t]+=p**sum(mask)*q**(len(w)-sum(mask))
    return dict(out)

def repeat_law(P,b):
    return {t:prod(P[x] for x in t) for t in product(P,repeat=b)}

def check_deletion():
    for p in (F(1,4),F(1,2),F(2,3),F(3,4)):
        for b in (1,2,3):
            P=repeat_law(trace_law('01',p),b); Q=repeat_law(trace_law('10',p),b)
            alphabet=sorted(P.keys()|Q.keys()); c=channel(tuple(P.get(a,F(0)) for a in alphabet),tuple(Q.get(a,F(0)) for a in alphabet))
            check('deletion erasure discrimination',c[4]==1-(1-p*p)**b)
            check('deletion erasure symmetry',c[5]==0)
    for u,v in [('0','1'),('01','00'),('010','101'),('001','011')]:
        for p in (F(1,3),F(1,2),F(3,4)):
            P=trace_law(u,p); Q=trace_law(v,p); alphabet=sorted(P.keys()|Q.keys())
            A=tuple(P.get(a,F(0)) for a in alphabet); B=tuple(Q.get(a,F(0)) for a in alphabet)
            swapped=channel(tuple(A[i]*B[j] for i in range(len(A)) for j in range(len(A))),tuple(B[i]*A[j] for i in range(len(A)) for j in range(len(A))))
            check('swapped-pair symmetry',swapped[4]>0 and swapped[5]==0)
            # Rational upper using J(original)>=d0: J(swapped)<=4 J(original).
            check('swapped-pair rational upper',swapped[4]<=4*channel(A,B)[4])
            # Concatenating the product law must yield the direct deletion law of uv.
            concat=defaultdict(F)
            for a in P:
                for b in Q:
                    concat[a+b]+=P[a]*Q[b]
            check('segmented-to-ordinary deletion',dict(concat)==trace_law(u+v,p))

def main():
    for k in range(1,5):
        for _ in range(5):
            check_product([random_channel() for i in range(k)])
            check_product([make_symmetric(F(rng.randrange(1,11),10)) for i in range(k)])
    for k in range(1,9):
        for _ in range(25):
            check_buckets([F(1,rng.randrange(1,10000)) if rng.randrange(2) else F(rng.randrange(1,11),10) for i in range(k)])
    for k in range(1,61):
        for J in (F(1),F(3,4),F(1,2),F(1,4),F(1,100),F(1,1000000)):
            mode=max(comb(k,d)*J**(-d) for d in range(1,k+1))
            total=(1+1/J)**k
            check('homogeneous shell uniform sqrt-k bound',36*k*mode*mode>=total*total)
    check_deletion()
    print('Exact rational finite verification (not an asymptotic or formal proof)')
    for name,count in sorted(checks.items()):
        print(f'{name:44s} {count:8,d} PASS')
    print(f'TOTAL {sum(checks.values()):,d} assertions passed')
    print('\nJ          old lower    fixed lower    spectral      old upper')
    for j in (F(1),F(3,4),F(1,2),F(1,4),F(1,10)):
        print(f'{str(j):9s} {str(1/j):12s} {str(max(1/j,4/(1+j))):14s} {str(1+1/j):13s} {1+2/j}')

if __name__=='__main__':
    main()
