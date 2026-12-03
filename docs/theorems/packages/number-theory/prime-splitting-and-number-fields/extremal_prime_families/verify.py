#!/usr/bin/env python3
"""Exact finite verification of the group/action construction (small examples).
No external packages required. This is not a verification of the general proof
or an explicit realization of the number fields by polynomials.
"""
from collections import Counter
from fractions import Fraction
from itertools import product, combinations
from pathlib import Path
import json


def field(p, r):
    if r not in (0, 1, 2):
        raise ValueError('finite checker implements extension degrees 0, 1, 2')
    vec = list(product(range(p), repeat=r))
    idx = {v: i for i, v in enumerate(vec)}
    if r == 2:
        c, b = next((c, b) for c, b in product(range(p), repeat=2)
                    if all((x*x+b*x+c) % p for x in range(p)))
    def add(v, w):
        return tuple((a+b) % p for a, b in zip(v, w))
    def mul(v, w):
        if r == 0:
            return ()
        if r == 1:
            return (v[0]*w[0] % p,)
        a0, a1 = v
        b0, b1 = w
        high = a1*b1
        return ((a0*b0-c*high) % p, (a0*b1+a1*b0-b*high) % p)
    plus = [[idx[add(v,w)] for w in vec] for v in vec]
    times = [[idx[mul(v,w)] for w in vec] for v in vec]
    scale = [[idx[tuple(a*x % p for x in v)] for v in vec] for a in range(p)]
    return vec, plus, times, scale


def cycles(perm):
    visited = set()
    lengths = []
    for i in range(len(perm)):
        if i not in visited:
            j, length = i, 0
            while j not in visited:
                visited.add(j)
                length += 1
                j = perm[j]
            assert j == i
            lengths.append(length)
    return tuple(sorted(lengths))


def check(p, r, d, s=None):
    if s is None:
        s = min(r, d)
    assert 0 <= s <= min(r, d) and (s > 0 or r == 0)
    E, plus, times, scale = field(p,r)
    b = len(E)
    n = p*b
    Z = list(product(range(p), repeat=d))
    zero = (0,)*d
    # Normalized projective representatives, first nonzero coordinate 1.
    forms = [l for l in Z if any(l) and next(x for x in l if x) == 1
             and (r == 0 or any(l[:s]))]
    t = len(forms)
    assert t == (p**d - (p**(d-s) if r else 1))//(p-1)
    def dot(l,z):
        return sum(a*b for a,b in zip(l,z)) % p
    def T(i):
        return E[i][:s] + (0,)*(d-s)
    pairs = list(combinations(range(t),2))
    fixed_diff = Counter()
    type_diff = Counter()
    split_patterns = Counter()
    union_fixed = union_type = 0
    joint_kernel = 0
    kernel_pair = Counter()
    identity = tuple(range(n))
    points = list(product(range(b),range(p)))
    group_size = b*b*(p-1)*p**d
    # Precompute ell(T(v*x)).
    shear = [[[dot(l,T(times[v][x])) for x in range(b)]
               for v in range(b)] for l in forms]
    for u,v,a,z in product(range(b),range(b),range(1,p),Z):
        inside = (u,v,a)==(0,0,1)
        fixed, types, is_id = [], [], []
        for i,l in enumerate(forms):
            c=dot(l,z)
            perm = tuple(plus[x][u]*p + (a*y+shear[i][v][x]+c)%p
                         for x,y in points)
            assert len(set(perm)) == n
            fx=sum(j==k for j,k in enumerate(perm))
            expected = (n if c==0 else 0) if inside else (0 if u else b)
            assert fx == expected, (p,r,d,u,v,a,z,l,fx,expected)
            fixed.append(fx)
            types.append(cycles(perm))
            is_id.append(perm==identity)
        joint_kernel += all(is_id)
        split_patterns[sum(is_id)]+=1
        union_fixed += len(set(fixed))>1
        union_type += len(set(types))>1
        for i,j in pairs:
            fixed_diff[i,j]+=fixed[i]!=fixed[j]
            type_diff[i,j]+=types[i]!=types[j]
            kernel_pair[i,j]+=is_id[i] and is_id[j]
    assert joint_kernel==1
    assert set(fixed_diff.values())=={2*(p-1)*p**(d-2)}
    assert set(kernel_pair.values())=={p**(d-2)}
    target=Fraction(2,n*n)
    fixed_values=sorted(set(Fraction(x,group_size) for x in fixed_diff.values()))
    type_values=sorted(set(Fraction(x,group_size) for x in type_diff.values()))
    assert fixed_values==[target]
    if p!=2 or r==0 or s==1:
        assert type_values==[target]
    elif s>=2:
        assert type_values[-1]>target
    if s==d or r==0:
        assert union_fixed==p**d-1
        h=(p**(d-1)-1)//(p-1)
        assert split_patterns[h]==p**d-1
    return dict(p=p,r=r,n=n,d=d,rank_T=s,fields=t,group_order=group_size,
                pair_closure_degree=group_size//p**(d-2),
                delta_fixed=[str(x) for x in fixed_values],
                delta_type=[str(x) for x in type_values],
                union_fixed=str(Fraction(union_fixed,group_size)),
                union_type=str(Fraction(union_type,group_size)),
                complete_split_count_histogram=dict(sorted(split_patterns.items())))


if __name__=='__main__':
    cases=[(2,0,3,None),(3,0,3,None),(2,1,4,None),(3,1,3,None),
           (3,2,2,None),(3,2,3,None),(2,2,2,None),(2,2,2,1),
           (2,2,3,None),(2,2,3,1)]
    results=[]
    for case in cases:
        row=check(*case)
        results.append(row)
        print(json.dumps(row,sort_keys=True),flush=True)
    output=Path(__file__).resolve().parent/'verification.json'
    output.write_text(json.dumps(results,indent=2)+'\n')
    print('All exact enumeration checks passed.')
