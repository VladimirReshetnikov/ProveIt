#!/usr/bin/env python3
"""Exact finite examples for square-step cubes of completely split primes.
No external dependencies. These examples are not a proof of the asymptotic theorem.
For a multiquadratic field Q(sqrt(d_1),...), a prime not dividing 2*prod(d_i)
splits completely iff each d_i is a nonzero square modulo p.
"""
import json
from math import isqrt

def sieve(n):
    s = bytearray(b'\1') * (n+1)
    s[:2] = b'\0\0'
    for p in range(2,isqrt(n)+1):
        if s[p]:
            s[p*p:n+1:p] = b'\0' * ((n-p*p)//p+1)
    return s

def is_prime(n):
    return n >= 2 and all(n % d for d in range(2,isqrt(n)+1))

def split(p, radicands):
    return p > 2 and all(pow(d % p,(p-1)//2,p)==1 for d in radicands)

def search(lo,hi,radicands,m,rmax):
    prime = sieve(max(hi,rmax))
    # Bit i indicates that lo+i is an unramified completely split prime.
    b = bytearray((hi-lo+8)//8)
    for p in range(lo,hi+1):
        if prime[p] and split(p,radicands):
            i=p-lo; b[i//8] |= 1 << (i%8)
    A=int.from_bytes(b,'little')
    steps=[((r-1)**2,r) for r in range(3,rmax+1) if prime[r] and (r-1)**2<=hi-lo]
    def dfs(B, chosen, total, start):
        if len(chosen)==m:
            a=lo+(B & -B).bit_length()-1
            return a,chosen
        for j in range(start,len(steps)):
            d,r=steps[j]
            if d<=total: continue
            U=B & (B >> d)
            if U:
                ans=dfs(U,chosen+[(d,r)],total+d,j+1)
                if ans is not None: return ans
        return None
    ans=dfs(A,[],0,0)
    if ans is None: return None
    a,ds=ans; offsets=[0]
    for d,r in ds: offsets += [x+d for x in offsets]
    vertices=sorted(a+x for x in offsets)
    assert len(set(vertices))==2**m and all(lo<=p<=hi for p in vertices)
    assert all(is_prime(p) and split(p,radicands) for p in vertices)
    assert all(is_prime(r) and d==(r-1)**2 for d,r in ds)
    assert all(d>sum(t for t,_ in ds[:i]) for i,(d,r) in enumerate(ds))
    return dict(radicands=radicands,search_interval=[lo,hi],dimension=m,base=a,
                prime_parameters=[r for d,r in ds],steps=[d for d,r in ds],
                vertices=vertices,diameter=sum(d for d,r in ds))

if __name__=='__main__':
    cases=[(100000,500000,[2],3,251),(100000,500000,[2,3,5],2,251),
           (100000,500000,[-1,2],3,251)]
    for case in cases:
        result=search(*case)
        assert result is not None,case
        print(json.dumps(result,sort_keys=True))
