#!/usr/bin/env python3
"""Exact finite checks of the reductions; NOT the imported fast counting engine."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd, prod

@lru_cache(None)
def factors(n):
    assert n >= 1
    a=[]; d=2
    while d*d<=n:
        while n%d==0: a.append(d); n//=d
        d+=1
    if n>1: a.append(n)
    return tuple(a)

def mu(n):
    f=factors(n)
    return (-1)**len(f) if len(f)==len(set(f)) else 0

def prime(n): return n>=2 and factors(n)==(n,)
def divisors(n): return [d for d in range(1,n+1) if n%d==0]
def trim(a):
    while a and a[-1]==0: a.pop()
    return a

def divpoly(a,b):
    a=trim(list(a)); assert b[-1]==1
    q=[0]*max(0,(len(a)-len(b)+1))
    while len(a)>=len(b):
        j=len(a)-len(b); c=a[-1]; q[j]=c
        for i,v in enumerate(b): a[i+j]-=c*v
        trim(a)
    return trim(q),a

@lru_cache(None)
def cyclo(n):
    a=[-1]+[0]*(n-1)+[1]
    for d in divisors(n)[:-1]:
        a,r=divpoly(a,cyclo(d)); assert not r
    return tuple(a)

for n in range(1,81):
    a=[int(gcd(u,n)==1) for u in range(n)]
    a[0]-=mu(n)
    assert not divpoly(a,cyclo(n))[1]
print('Ramanujan identity: 80 cyclotomic polynomial divisibility checks passed.')

for n in range(2,501):
    coeff=Counter(factors(n))
    for p in coeff:
        a=-mu(n)*sum(mu(d)*factors(n//d).count(p) for d in divisors(n))
        assert a==int(prime(n))*coeff[p]
for n in range(1,501):
    assert sum(mu(n//(d*d)) for d in divisors(n) if n%(d*d)==0)==(-1)**len(factors(n))
    for k in (1,2):
        a=sum(mu(d)*(n//d)**k for d in divisors(n))
        b=n**k
        for p in set(factors(n)): b=b//p**k*(p**k-1)
        assert a==b
print('Prime indicator (formal log coefficients), Liouville and Jordan identities: passed.')

for y in range(2,61):
    for z in range(y):
        pairs=[(a,(a*z-1)//y) for a in range(y) if a*z>=1 and (a*z-1)%y==0 and (a*z-1)//y<y]
        assert len(pairs)==int(gcd(z,y)==1)
print('Canonical inverse witness: all residues for moduli 2..60 passed.')

# Direct indicator computed using the formal log coefficient identity.
def prime_from_identity(n):
    if n<2: return 0
    # Coefficient of log of one prime divisor, divided by its multiplicity.
    p=factors(n)[0]; c=factors(n).count(p)
    s=-mu(n)*sum(mu(d)*factors(n//d).count(p) for d in divisors(n))
    assert s%c==0
    return s//c

for n in range(2,151):
    for ordered in (True,False):
        rng=range(2,n-1 if ordered else n//2+1)
        assert sum(prime_from_identity(p)*prime_from_identity(n-p) for p in rng)==sum(prime(p) and prime(n-p) for p in rng)
for h in (0,2,6,30):
    assert sum(prime_from_identity(n)*prime_from_identity(n+h) for n in range(2,151))==sum(prime(n) and prime(n+h) for n in range(2,151))
assert sum(prime_from_identity(n*n+1) for n in range(1,41))==sum(prime(n*n+1) for n in range(1,41))
print('Correlated prime counts: Goldbach, shifts and n^2+1 passed.')
print('Examples: unordered Goldbach(100) =',sum(prime(p) and prime(100-p) for p in range(2,51)), '; twin starts <=1000 =',sum(prime(n) and prime(n+2) for n in range(2,1001)))

# Enumerate witnesses exactly, independently of factorization multiplicity lists.
def events(m,K,test,distinct=False):
    return tuple((p,j) for p in range(2,m+1) if prime(p)
                 for j in range(1,(1 if distinct else K)+1) if m%p**j==0 and test(p))

def invert(rows,K,s):
    ids=list(product(range(K+1),repeat=s))
    direct=Counter(); M=Counter()
    for w,es in rows:
        a=tuple(map(len,es)); assert max(a,default=0)<=K
        direct[a]+=w
        # Explicit increasing tuples of events, not binomial coefficients.
        counts=[[sum(1 for _ in combinations(e,r)) for r in range(K+1)] for e in es]
        for r in ids: M[r]+=w*prod(counts[i][r[i]] for i in range(s))
    H={a:sum((-1)**sum(ri-ai for ri,ai in zip(r,a))*prod(comb(ri,ai) for ri,ai in zip(r,a))*M[r] for r in ids if all(ri>=ai for ri,ai in zip(r,a))) for a in ids}
    assert all(H[a]==direct[a] for a in ids)
    return H

rows=[]
for n in range(2,151):
    es=(events(n,6,lambda p:p**3>n),events(n+1,6,lambda p:p**3>n),events(n+1,6,lambda p:p**3>n and p<=19,True))
    assert len(es[0])==sum(p**3>n for p in factors(n))
    assert len(es[1])==sum(p**3>n for p in factors(n+1))
    assert len(es[2])==sum(p**3>n and p<=19 for p in set(factors(n+1)))
    rows.append((mu(n)*(n-50),es))
invert(rows,6,3)
print('Three-dimensional histogram: signed weights, overlapping ranges, multiplicities passed.')

rows=[]; expected=0
for p in range(3,501):
    if not prime(p): continue
    f=sorted(factors(p-1),reverse=True)+[1,1]
    expected+=int(f[0]**2<=p-1 and f[1]**3<=p-1)
    rows.append((1,(events(p-1,3,lambda q:q*q>p-1),events(p-1,3,lambda q:q**3>p-1))))
H=invert(rows,3,2)
assert H[0,0]+H[0,1]==expected
print('Finite PD CDF (V1<=1/2, V2<=1/3), p<=500:',expected,'of',len(rows),'passed.')

for N in (10,50,200,1000):
    for K in (2,3,4):
        S=L=R=actual=0
        for n in range(2,N+1):
            a=max(factors(n)); b=max(factors(n+1)); actual+=int(a<b)
            s=int(not events(n,2*K,lambda p:p**K>n) and not events(n+1,2*K,lambda p:p**K>n))
            S+=s
            def wins(m,other):
                return sum(not events(m,2*K,lambda q:q>p,True) and not events(other,2*K,lambda q:q>=p,True) for p,j in events(m,2*K,lambda p:p**K>n,True))
            l=wins(n+1,n); r=wins(n,n+1)
            assert (s,l,r)==(int(max(a,b)**K<=n),int(a<b and b**K>n),int(a>b and a**K>n))
            L+=l;R+=r
        assert L+R+S==N-1 and L<=actual<=L+S
        if N==1000: print(f'Ordering N={N}, K={K}: interval [{L},{L+S}], direct={actual}, S={S}.')
print('Largest-factor ordering partition: 12 input combinations passed.')

for N in range(1,21):
    pairs=[(a,d) for d in range(1,N+1) for a in range(d+1) if gcd(a,d)==1]
    ref=sorted(Fraction(a,d) for a,d in pairs)
    M=1<<(N*N).bit_length()
    def rank(j): return sum(M*a<=j*d for a,d in pairs)
    for r,target in enumerate(ref):
        if r==0: assert target==0;continue
        lo,hi=0,M
        while hi-lo>1:
            mid=(lo+hi)//2
            if rank(mid)>=r+1: hi=mid
            else: lo=mid
        hits=[Fraction(a,d) for a,d in pairs if lo*d<M*a<=hi*d]
        assert hits==[target]
print('Farey dyadic rank selection: all ranks for N=1..20 passed.')
print('ALL FINITE CHECKS PASSED. No asymptotic engine or Lean proof was executed.')
