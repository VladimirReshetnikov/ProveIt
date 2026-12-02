#!/usr/bin/env python3
"""Finite checks for the Frobenius-moment note (stdlib only).

This is not an analytic proof or a Lean verification. Exact integer/fraction
arithmetic is used for group tests and prime-log enclosures. The empirical
interval is MUCH smaller than the proved sufficient interval.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations, combinations_with_replacement, product
from math import factorial, gcd, isqrt
import argparse
import json


def cycles(g):
    seen = set()
    out = []
    for i in range(len(g)):
        if i in seen:
            continue
        j, length = i, 0
        while j not in seen:
            seen.add(j)
            j = g[j]
            length += 1
        out.append(length)
    return out


def power_fixed(g, j):
    result = 0
    for i in range(len(g)):
        z = i
        for _ in range(j):
            z = g[z]
        result += z == i
    return result


def multiset_fixed_dp(g, r):
    # Each cycle independently chooses a nonnegative common multiplicity.
    h = [1] + [0] * r
    for length in cycles(g):
        for j in range(length, r + 1):
            h[j] += h[j - length]
    return h


def multiset_fixed_direct(g, j):
    return sum(tuple(sorted(g[i] for i in z)) == z
               for z in combinations_with_replacement(range(len(g)), j))


def newton(h):
    b = [0] * len(h)
    for j in range(1, len(h)):
        b[j] = j*h[j] - sum(b[v]*h[j-v] for v in range(1, j))
    return b


def symbolic_newton(r):
    # Represent an h-monomial as a sorted tuple of indices.
    polys = [{}]
    for j in range(1, r + 1):
        cur = Counter({(j,): j})
        for v in range(1, j):
            for a, c in polys[v].items():
                cur[tuple(sorted(a + (j-v,)))] -= c
        cur = {a:c for a,c in cur.items() if c}
        assert all(sum(a) == j for a in cur)
        assert sum(abs(c) for c in cur.values()) <= 2**j-1
        polys.append(cur)
    return polys


def parity(g):
    return (len(g) - len(cycles(g))) % 2


def act(g, point, symmetric=False):
    z = tuple(g[i] for i in point)
    return tuple(sorted(z)) if symmetric else z


def orbit_partition(N, points, symmetric=False):
    remaining = set(points)
    result = []
    while remaining:
        point = min(remaining)
        orbit = frozenset(act(n, point, symmetric) for n in N)
        assert orbit <= remaining
        remaining.difference_update(orbit)
        result.append(orbit)
    return result


def check_groups():
    pols = symbolic_newton(12)
    coeff_norms = [sum(abs(c) for c in P.values()) for P in pols[1:]]
    checked_perms = direct_checks = 0
    for n in range(1, 8):
        for g in permutations(range(n)):
            h = multiset_fixed_dp(g, 6)
            b = newton(h)
            for j in range(1, 7):
                expected = power_fixed(g, j)
                assert expected == sum(e for e in cycles(g) if j % e == 0)
                assert b[j] == expected
                val = sum(c*prod_int(h[k] for k in a) for a,c in pols[j].items())
                assert val == expected
                if n <= 4 and j <= 4:
                    assert h[j] == multiset_fixed_direct(g, j)
                    direct_checks += 1
            checked_perms += 1
    coset_checks = 0
    for n in range(2, 6):
        G = list(permutations(range(n)))
        N = [g for g in G if parity(g) == 0]
        for symmetric in (False, True):
            for j in (1, 2, 3):
                points = list(combinations_with_replacement(range(n), j) if symmetric
                              else product(range(n), repeat=j))
                orbits = orbit_partition(N, points, symmetric)
                for a in (0, 1):
                    fiber = [g for g in G if parity(g) == a]
                    rep = fiber[0]
                    avg = Fraction(sum(sum(act(g,z,symmetric)==z for z in points)
                                       for g in fiber), len(fiber))
                    fixed_orbits = sum(frozenset(act(rep,z,symmetric) for z in orbit)==orbit
                                       for orbit in orbits)
                    assert avg == fixed_orbits
                    coset_checks += 1
    # Additional exact check of the sixth falling-factorial moment on S_6.
    for n in range(2, 7):
        G = list(permutations(range(n)))
        for t in range(1, n+1):
            avg = Fraction(sum(falling(power_fixed(g,1),t) for g in G),len(G))
            assert avg == 1
    return {'permutations_checked':checked_perms,
            'direct_multiset_checks':direct_checks,
            'coset_orbit_checks':coset_checks,
            'newton_coefficient_l1_norms_j_1_to_12':coeff_norms}


def prod_int(xs):
    v=1
    for x in xs:
        v*=x
    return v


def falling(n,t):
    return prod_int(range(n-t+1,n+1)) if n>=t else 0


def sieve(n):
    a=bytearray(b'\1')*(n+1)
    a[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if a[p]:
            a[p*p:n+1:p]=b'\0'*((n-p*p)//p+1)
    return (p for p in range(2,n+1) if a[p])


def log_partial(u, terms):
    t=(u-1)/(u+1)
    v=t
    total=Fraction(0)
    for k in range(terms):
        total+=2*v/(2*k+1)
        v*=t*t
    return total


def log_dyadic_bounds(p,bits=40):
    """Return integers l,u such that l/2**bits <= log(p) <= u/2**bits.

    For t in [0,1/3], N terms of the atanh series have error <=
    3/3**(2*N+1). Choose N so the total tail is <= one dyadic unit.
    """
    h=p.bit_length()-1
    scale=1<<bits
    N=1
    while (h+1)*3*scale > 3**(2*N+1):
        N+=1
    s=h*log_partial(Fraction(2),N)+log_partial(Fraction(p,1<<h),N)
    l=(s.numerator*scale)//s.denominator
    return l,l+2


def monomial_indices(weights,r):
    result=[]
    for t in range(r+1):
        for inds in combinations_with_replacement(range(len(weights)),t):
            if sum(weights[i] for i in inds)<=r:
                result.append(inds)
    return result


def gram_exact(values):
    n=len(values[0])
    return [[Fraction(sum(v[i]*v[j] for v in values),len(values))
             for j in range(n)] for i in range(n)]


def rref_rank(A):
    A=[[Fraction(x) for x in row] for row in A]
    rank=0
    for c in range(len(A[0])):
        p=next((k for k in range(rank,len(A)) if A[k][c]),None)
        if p is None:
            continue
        A[p],A[rank]=A[rank],A[p]
        u=A[rank][c]
        A[rank]=[x/u for x in A[rank]]
        for j in range(len(A)):
            if j!=rank and A[j][c]:
                u=A[j][c]
                A[j]=[a-u*b for a,b in zip(A[j],A[rank])]
        rank+=1
        if rank==len(A):
            break
    return rank


def example(x=200000,bits=40):
    # The sign of sqrt(5) is free, sqrt(2) and i are negated for p=3 mod 8.
    # Feature order: b_1(f1), b_1(f2), b_1(f3), b_2(f1), b_2(f2), b_2(f3).
    weights=[1,1,1,2,2,2]
    monoms=monomial_indices(weights,2)
    feature_vectors=[(0,0,0,2,2,2),(2,0,0,2,2,2)]
    mono_vectors=[tuple(prod_int(v[i] for i in m) for m in monoms)
                  for v in feature_vectors]
    exact=gram_exact(mono_vectors)
    assert all(z.denominator==1 for row in exact for z in row)
    assert rref_rank(exact)==2
    scale=1<<bits
    # Group by sign of sqrt(5); sum rigorous lower/upper numerators.
    sums=[[0,0],[0,0]]
    counts=[0,0]
    B=2*20*8*4
    for p in sieve(2*x):
        if p<=x or p>=2*x or p%8!=3 or gcd(p,B*8)!=1:
            continue
        assert pow(2,(p-1)//2,p)==p-1
        assert pow(p-1,(p-1)//2,p)==p-1
        sign=int(pow(5,(p-1)//2,p)==1)
        counts[sign]+=1
        lo,hi=log_dyadic_bounds(p,bits)
        # w(p/x) = weight_numerator / x**8
        weight=630*(p-x)**4*(2*x-p)**4
        sums[sign][0]+=weight*lo
        sums[sign][1]+=weight*hi
    norm=Fraction(4,x**9*scale) # phi(8)/x times common denominator
    intervals=[]
    max_error=Fraction(0)
    all_round=True
    for i in range(len(monoms)):
        row=[]
        for j in range(len(monoms)):
            lo=norm*sum(sums[a][0]*mono_vectors[a][i]*mono_vectors[a][j]
                        for a in range(2))
            hi=norm*sum(sums[a][1]*mono_vectors[a][i]*mono_vectors[a][j]
                        for a in range(2))
            target=exact[i][j]
            max_error=max(max_error,abs(lo-target),abs(hi-target))
            all_round &= (target-Fraction(1,2)<lo<=hi<target+Fraction(1,2))
            row.append([float(lo),float(hi)])
        intervals.append(row)
    # Proved cutoff for the general r=2 algorithm; not enumerated here.
    d,r,q=2,2,8
    Hstar=1+(q-1).bit_length()+(2*r+1)*(B-1).bit_length()
    cutoff=(88000*4*Hstar*(2*d)**(2*r))**2
    return {'x':x,'q':8,'a':3,'polynomials':['T^2-5','T^2-2','T^2+1'],
            'counts_by_sign_sqrt5':counts,'monomial_indices':monoms,
            'features':['b_11','b_21','b_31','b_12','b_22','b_32'],
            'exact_gram':[[int(z) for z in row] for row in exact],
            'exact_gram_rank':rref_rank(exact),
            'observed_gram_log_enclosures_approx_for_display':intervals,
            'max_abs_error_upper_bound':float(max_error),
            'all_entries_round_to_true_values':bool(all_round),
            'theorem_sufficient_x_not_run':cutoff,
            'note':'Exact interval arithmetic used internally; displayed endpoints converted to floats. Small-x test is illustrative, not certified by the analytic cutoff.'}


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--x',type=int,default=200000)
    p.add_argument('--output',default='verification.json')
    a=p.parse_args()
    if a.x<2:
        raise SystemExit('x must be at least 2')
    result={'finite_checks':check_groups(),'prime_example':example(a.x)}
    with open(a.output,'w') as f:
        json.dump(result,f,indent=2)
        f.write('\n')
    print(json.dumps({'finite_checks':result['finite_checks'],
                      'prime_example_summary':{k:v for k,v in result['prime_example'].items()
                         if k not in ('exact_gram','observed_gram_log_enclosures_approx_for_display','monomial_indices')}},indent=2))

if __name__=='__main__':
    main()
