#!/usr/bin/env python3
"""Finite checks of elementary lemmas, not a proof of asymptotic statements.

No external dependencies.  Run: python3 verify.py
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
import json


def aps(n, k):
    return [tuple(a + i*d for i in range(k))
            for d in range(1, (n-1)//(k-1)+1)
            for a in range(1, n-(k-1)*d+1)]


def masks(xs):
    return [frozenset(xs[i] for i in range(len(xs)) if mask >> i & 1)
            for mask in range(1 << len(xs))]


def prime(n):
    return n >= 2 and all(n%d for d in range(2, int(n**.5)+1))


def check_finite_field():
    tests = 0
    for n in range(3, 12):
        P = next(P for P in range(2*n+1, 4*n) if prime(P))
        for k in range(3, min(5, n)+1):
            host = set(aps(n, k))
            pair_counts = Counter(pair for e in host for pair in combinations(e, 2))
            assert max(pair_counts.values(), default=0) <= comb(k,2)
            for m in range(k, n+1):
                mapped = Counter()
                # Count (map, preimage AP) witnesses of every host AP.
                # This is at least the number of maps witnessing the host AP.
                for e in aps(m,k):
                    for a in range(P):
                        for b in range(1,P):
                            x = tuple((a+b*i)%P for i in e)
                            if all(1<=y<=n for y in x):
                                assert len(set(x)) == k
                                assert len({x[i+1]-x[i] for i in range(k-1)}) == 1
                                target = tuple(sorted(x))
                                assert target in host
                                mapped[target] += 1
                expected = 2*len(aps(m,k))
                assert all(mapped[e] == expected for e in host)
                assert expected <= 2*m*m
                tests += 1
    return tests


def check_modular():
    tests = 0
    for q in range(4, 31):
        half=q//2
        for k in range(3, 6):
            # Any modular progression inside the chosen half interval either
            # has zero step or is an ordinary progression, even for composite q.
            ordinary=set(aps(half,k))
            for a in range(q):
                for b in range(q):
                    x=tuple((a+i*b)%q for i in range(k))
                    if all(1<=y<=half for y in x):
                        assert (b==0 and len(set(x))==1) or tuple(sorted(x)) in ordinary
                        tests+=1
    return tests


def check_fingerprints():
    tests=0
    for n in range(1, 6):
        subsets=masks(list(range(n)))
        for s in range(1,4):
            count=Counter()
            for T in product(subsets, repeat=s):
                count[len(frozenset().union(*T))]+=1
            for t in range(n+1):
                assert count[t] == comb(n,t)*(2**s-1)**t
            for p in [Fraction(1,3), Fraction(1,2), Fraction(1)]:
                for u in range(n+1):
                    exact=sum(count[t]*p**t for t in range(u+1))
                    bound=sum(comb(n,t)*p**t*2**(s*t) for t in range(u+1))
                    assert exact<=bound
                    tests+=1
    return tests


def check_moments():
    tests=0
    # Check exact variance formula by full enumeration for small AP hypergraphs.
    for n in range(3, 10):
        for k in range(3, min(n,5)+1):
            for V in [list(range(1,n+1)), list(range(1,n+1,2))]:
                edges=[frozenset(e) for e in aps(n,k) if set(e)<=set(V)]
                for p in [Fraction(1,3), Fraction(1,2), Fraction(3,4)]:
                    mean=second=Fraction(0)
                    for S in masks(V):
                        pr=p**len(S)*(1-p)**(len(V)-len(S))
                        z=sum(e<=S for e in edges)
                        mean+=pr*z
                        second+=pr*z*z
                    assert mean==len(edges)*p**k
                    var=second-mean**2
                    cov=sum(p**len(e|f)-p**(2*k) for e in edges for f in edges)
                    assert var==cov
                    tests+=1
    return tests


def check_blocks():
    tests=0
    for k in range(3, 8):
        # Small actual narrow blocks, separated by three dyadic levels.
        blocks=[range(2**j,2**j+2**j//(4*k)) for j in (5,8,11)]
        color={x:i for i,B in enumerate(blocks) for x in B}
        # First two AP terms determine all other terms.
        for a,b in combinations(sorted(color),2):
            d=b-a
            seq=[a+i*d for i in range(k)]
            if all(x in color for x in seq):
                assert len({color[x] for x in seq})==1
                tests+=1
    return tests


def check_exponents():
    tests=0
    for k in range(3,101):
        for gamma in [Fraction(1,100), Fraction(1,10),Fraction(1,2),Fraction(1)]:
            assert (k-1)*(1-gamma/(2*k))>gamma/4
            assert gamma/4+k*gamma/(2*k)==3*gamma/4<gamma
            assert 0<gamma/(2*k)<1
            assert gamma/16/(k-1)<1
            tests+=1
    return tests


if __name__=='__main__':
    result={f.__name__:f() for f in [check_finite_field,check_modular,check_fingerprints,
                                      check_moments,check_blocks,check_exponents]}
    print(json.dumps({'status':'PASS','checks':result,
                      'scope':'Finite consistency checks only; not formal verification.'},indent=2))
