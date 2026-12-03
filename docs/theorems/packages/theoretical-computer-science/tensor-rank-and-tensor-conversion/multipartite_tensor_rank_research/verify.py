#!/usr/bin/env python3
"""Exact arithmetic checks for the mass law and spectral-deficit bounds.

These checks test finite examples and identities, not the imported theorems or
all possible spectral points. Python 3.9+, standard library only.
"""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from heapq import heapify, heappop, heappush
from random import Random
from math import isqrt


def rank_exponent(m):
    M, b = sum(m), max(m)
    return Q(M * M, 4) - max(Q(0), b-Q(M, 2))**2


def max_cut(m):
    M = sum(m)
    return max(s * (M-s) for bits in product((0, 1), repeat=len(m))
               for s in [sum(a*b for a,b in zip(m,bits))])


def omega(x, y, z):
    a,b,c = sorted((Q(x),Q(y),Q(z)))
    if not a or 1/a > 1/b+1/c:
        return b+c
    return (a*b+b*c+c*a)**2/(4*a*b*c)


def certificate(m):
    M = sum(m)
    if 2*max(m) >= M:
        return Q(max(m)*(M-max(m))), 2
    h = list(m)
    heapify(h)
    while len(h) >= 3:
        a,b = heappop(h),heappop(h)
        if 2*(a+b) <= M:
            heappush(h,a+b)
        else:
            heappush(h,a); heappush(h,b)
            break
    assert len(h) in (2,3) and all(2*a <= M for a in h)
    if len(h) == 2:
        a,b = h
        assert a == b
        return Q(a*b), 2
    a,b,c = h
    return omega(a*b,b*c,c*a), 3


def check_mass_profiles():
    count = triples = 0
    for r in range(2,9):
        for m in combinations_with_replacement(range(1,8),r):
            g,c = rank_exponent(m),max_cut(m)
            cert,bins = certificate(m)
            assert cert == g, (m,cert,g)
            assert c <= g <= Q(9,8)*c
            assert (g == Q(9,8)*c) == (r == 3 and len(set(m)) == 1)
            if 2*max(m) <= sum(m):
                assert (g == c) == any(2*sum(a*b for a,b in zip(m,bits)) == sum(m)
                                         for bits in product((0,1),repeat=r))
            count += 1
            triples += bins == 3
    return count,triples


def check_vertex_splits():
    rng = Random(20261203)
    count = 0
    for _ in range(300):
        r = rng.randrange(2,10)
        k = rng.randrange(2,r+1)
        labels = list(range(k))+[rng.randrange(k) for _ in range(r-k)]
        a = [rng.randrange(1,8) for _ in range(r)]
        masses = [sum(a[i] for i in range(r) if labels[i] == j) for j in range(k)]
        edges = [(i,j,a[i]*a[j]) for i,j in combinations(range(r),2) if labels[i]!=labels[j]]
        c = max(sum(w for i,j,w in edges if bits[i]!=bits[j])
                for bits in product((0,1),repeat=r))
        assert c == max_cut(masses)
        count += 1
    return count


def check_deficits(d):
    r = len(d)
    n = r-1
    eta = []
    for i in range(r):
        alpha = sum(d[i][j] for j in range(r) if j != i)/n
        beta = sum(d[j][k] for j,k in combinations(range(r),2) if i not in (j,k))/(n*n)
        e = 1-alpha-beta
        assert e >= 0
        if e < Q(1,4):
            assert (1-alpha)**2 <= e and beta**2 <= e
        eta.append(e)
    for k,e in enumerate(sorted(eta)):
        assert e >= Q(k*k,36*n*n), (r,k,e)
    # Exact evaluation of q^(n^2 f_i) is only rational if exponents integral;
    # the inequalities above are checked in Q without numerical rounding.
    return eta


def cut_metric(bits):
    return [[Q(int(a!=b)) for b in bits] for a in bits]


def triple_metric(labels,m):
    # Unit vectors u_1,u_2,u_3 with x*u_1+y*u_2+z*u_3=0 exist by the
    # triangle inequalities. Set d_ij=(1-<u_i,u_j>)/2. For nonnegative
    # masses t, sum_{i<j}t_i*t_j*d_ij=(sum(t)^2-||sum(t_i*u_i)||^2)/4,
    # so the exact quadratic mass inequality holds. We test admissible
    # price tables here; we do not assume these are all spectral points.
    x,y,z=m
    assert max(m)*2 <= sum(m)
    dd=[[Q(0) for j in range(3)] for i in range(3)]
    for i,j in combinations(range(3),2):
        k=3-i-j
        dd[i][j]=dd[j][i]=Q((m[i]+m[j])**2-m[k]**2,4*m[i]*m[j])
        assert 0 <= dd[i][j] <= 1
    return [[dd[i][j] for j in labels] for i in labels]


def check_metrics():
    cuts=0
    for r in range(3,11):
        for b in product((0,1),repeat=r-1):
            check_deficits(cut_metric((0,)+b))
            cuts+=1
    rng=Random(12345)
    triples=0
    for _ in range(400):
        r=rng.randrange(3,20)
        labels=[0,1,2]+[rng.randrange(3) for _ in range(r-3)]
        rng.shuffle(labels)
        while True:
            m=[rng.randrange(1,20) for _ in range(3)]
            if 2*max(m)<=sum(m): break
        d=triple_metric(labels,m)
        check_deficits(d)
        triples+=1
    # Center cuts give equality for a single branch and force an exact gap.
    for r in range(3,30):
        n=r-1
        eta=check_deficits(cut_metric((1,)+(0,)*n))
        assert eta[0]==0 and all(e == Q((n-1)**2,n*n) for e in eta[1:])
    return cuts,triples


def main():
    m,t=check_mass_profiles()
    print(f"PASS: {m} positive integer mass profiles; {t} three-bin certificates.")
    print(f"PASS: {check_vertex_splits()} explicit weighted multipartite graphs; all vertex cuts checked.")
    c,t=check_metrics()
    print(f"PASS: {c} cut price tables and {t} rational three-block mass-admissible price tables.")
    print("PASS: exact center-cut deficits for 3 through 29 parties.")
    print("\nExamples (rank exponent, maximum flattening exponent):")
    for masses in [(1,1,1),(4,4,4),(2,2,2,2,2),(2,3,4),(1,2,3,4),(1,2,8)]:
        print(f"  {masses}: {rank_exponent(masses)}, {max_cut(masses)}")
    print("\nAll checks passed. These are finite sanity checks, not a proof assistant verification.")


if __name__ == '__main__':
    main()
