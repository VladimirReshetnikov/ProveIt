#!/usr/bin/env python3
"""Exact finite-scale counts illustrating the marked partition law.
No external dependencies. These experiments are not part of the proof.
"""
import argparse
from array import array
from collections import Counter
import csv
from fractions import Fraction
from math import isqrt, log
from pathlib import Path


def iroot(n, k):
    lo, hi = 0, n + 1
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**k <= n:
            lo = mid
        else:
            hi = mid
    return lo


def sieve(limit):
    spf = array('I', [0]) * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if spf[p] == 0:
            for m in range(p * p, limit + 1, p):
                if spf[m] == 0:
                    spf[m] = p
    omega = bytearray(limit + 1)
    pmax = array('I', [1]) * (limit + 1)
    for m in range(2, limit + 1):
        p = spf[m] or m
        q = m // p
        omega[m] = omega[q] + 1
        pmax[m] = max(p, pmax[q])
    # Independent elementary trial-division check.
    for m in range(2, min(limit, 1000) + 1):
        q, p, factors = m, 2, []
        while p * p <= q:
            while q % p == 0:
                factors.append(p)
                q //= p
            p += 1
        if q > 1:
            factors.append(q)
        assert len(factors) == omega[m] and max(factors) == pmax[m]
    return spf, omega, pmax


def run(scales, dest):
    spf, omega, pmax = sieve(max(scales))
    dest.mkdir(parents=True, exist_ok=True)
    with (dest / 'smooth_residues.csv').open('w', newline='') as f, \
         (dest / 'bin_decoupling.csv').open('w', newline='') as g:
        sw, bw = csv.writer(f), csv.writer(g)
        sw.writerow(['x', 'pairs', 'threshold', 'r', 's', 'i', 'j',
                     'joint_smooth_residue_count', 'joint_smooth_residue_density',
                     'predicted_limiting_density', 'all_smooth_pairs',
                     'conditional_residue_frequency'])
        bw.writerow(['x', 'pairs', 'J', 'r', 's', 'observed_bin_vectors',
                     'tv_numerator', 'tv_denominator', 'total_variation'])
        for x in scales:
            # Bins (x^(1/3), x^(2/3)] and (x^(2/3), x]; exact boundaries.
            lower, middle = iroot(x, 3), iroot(x*x, 3)
            b1, b2 = bytearray(x + 1), bytearray(x + 1)
            for m in range(2, x + 1):
                p = spf[m] or m
                q = m // p
                b1[m] = b1[q] + (lower < p <= middle)
                b2[m] = b2[q] + (middle < p <= x)
            threshold = isqrt(x)
            configs = [(2,2),(2,3),(3,3)]
            hist = {rs: Counter() for rs in configs}
            smooth = {rs: Counter() for rs in configs}
            bins = Counter()
            total_smooth = 0
            for n in range(1, x):
                m = n+1
                c = (b1[n], b2[n], b1[m], b2[m])
                bins[c] += 1
                ok = pmax[n] <= threshold and pmax[m] <= threshold
                total_smooth += ok
                for r,s in configs:
                    i,j = omega[n] % r, omega[m] % s
                    hist[r,s][c,i,j] += 1
                    if ok:
                        smooth[r,s][i,j] += 1
            assert sum(bins.values()) == x-1
            for r,s in configs:
                hh, ss = hist[r,s], smooth[r,s]
                assert sum(hh.values()) == x-1 and sum(ss.values()) == total_smooth
                # Exact TV from empirical joint law to empirical bin marginal
                # times uniform residues. Not the TV distance to the PD law.
                num = 0
                for c, count in bins.items():
                    assert sum(hh[c,i,j] for i in range(r) for j in range(s)) == count
                    for i in range(r):
                        for j in range(s):
                            num += abs(r*s*hh[c,i,j] - count)
                tv = Fraction(num, 2*(x-1)*r*s)
                bw.writerow([x,x-1,3,r,s,len(bins),tv.numerator,tv.denominator,float(tv)])
                for i in range(r):
                    for j in range(s):
                        count = ss[i,j]
                        sw.writerow([x,x-1,threshold,r,s,i,j,count,count/(x-1),
                                     (1-log(2))**2/(r*s),total_smooth,
                                     count/total_smooth if total_smooth else ''])
            # Exact parity Fourier inversion on the simultaneous smoothness event.
            ss = smooth[2,2]
            coeff = {(a,b): sum((-1)**(a*i+b*j)*ss[i,j]
                                for i in range(2) for j in range(2))
                     for a in range(2) for b in range(2)}
            for i in range(2):
                for j in range(2):
                    assert 4*ss[i,j] == sum((-1)**(a*i+b*j)*coeff[a,b]
                                            for a,b in coeff)
            print(f'x={x}: {total_smooth} simultaneous square-root-smooth pairs; '
                  f'density={total_smooth/(x-1):.8f}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--scales', type=int, nargs='+', default=[10000,100000,1000000])
    parser.add_argument('--output', type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    if any(x < 2 for x in args.scales):
        parser.error('scales must be at least 2')
    run(sorted(set(args.scales)), args.output)
