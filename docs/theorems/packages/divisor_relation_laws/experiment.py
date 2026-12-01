#!/usr/bin/env python3
"""Reproducible numerical diagnostics; not part of the proof.
Requires Python 3 and NumPy. Prime averages enumerate actual divisors uniformly.
"""
import argparse, csv, math, itertools
from pathlib import Path
import numpy as np


def spf_sieve(n):
    spf = list(range(n + 1))
    for p in range(2, math.isqrt(n) + 1):
        if spf[p] == p:
            for j in range(p*p, n+1, p):
                if spf[j] == j:
                    spf[j] = p
    return spf


def divisors(n, spf):
    d = [1]
    while n > 1:
        p = spf[n]; e = 0
        while n % p == 0:
            n //= p; e += 1
        d = [a*p**j for a in d for j in range(e+1)]
    return d


def collision(sorted_values, eps):
    # Ordered pairs, including diagonal; finite-prime average is exact
    # apart from floating-point evaluation of logarithms and boundary tests.
    a = np.asarray(sorted_values)
    lo = np.searchsorted(a, a-eps, side='left')
    hi = np.searchsorted(a, a+eps, side='right')
    return (hi-lo).sum() / a.size**2


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--x', type=int, default=100000)
    ap.add_argument('--samples', type=int, default=500000)
    ap.add_argument('--seed', type=int, default=20261130)
    ap.add_argument('--out', type=Path, default=Path(__file__).resolve().parent/'diagnostics.csv')
    args = ap.parse_args()
    eps = np.array([.1,.03,.01,.003,.001,.0003,.0001])
    rng = np.random.default_rng(args.seed)
    # Mark aggregation: +1,-1,0 for difference; -2,-1,0,1,2 for product relation.
    pair = rng.dirichlet([.25,.25,.5], size=args.samples)
    y = np.abs(pair[:,0]-pair[:,1])
    del pair
    prod = rng.dirichlet(np.array([1,4,6,4,1])/16, size=args.samples)
    z = np.abs(prod @ np.array([-2,-1,0,1,2]))
    del prod
    spf = spf_sieve(args.x)
    primes = [p for p in range(3,args.x+1) if spf[p] == p]
    avg = np.zeros((2,len(eps)))
    for p in primes:
        d = np.sort(np.log(np.array(divisors(p-1,spf),dtype=float))/math.log(p-1))
        sums = np.sort((d[:,None]+d[None,:]).ravel())
        for i,e in enumerate(eps):
            avg[0,i] += collision(d,e)
            avg[1,i] += collision(sums,e)
    avg /= len(primes)
    # Verify the zero-mark proportions by enumeration, not sampling.
    for k in range(1,7):
        c = sum(sum(b[:k])==sum(b[k:]) for b in itertools.product((0,1),repeat=2*k))
        assert c == math.comb(2*k,k)
    with args.out.open('w', newline='') as f:
        w = csv.writer(f)
        w.writerow(['relation','epsilon','prime_cutoff','prime_count','prime_average','PD_samples','PD_probability','PD_mc_se','PD_prob_divided_by_eps_power','exponent','asymptotic_constant_if_known'])
        for label,samples,exponent,prime_avg,c in [('pair',y,.5,avg[0],2*math.sqrt(2)/math.pi),('product_2_vs_2',z,.625,avg[1],None)]:
            for e,v in zip(eps,prime_avg):
                prob = np.mean(samples <= e)
                w.writerow([label,e,args.x,len(primes),v,args.samples,prob,math.sqrt(prob*(1-prob)/args.samples),prob/e**exponent,exponent,c if c is not None else ''])
    print(f'{len(primes)} primes, {args.samples} samples per model, seed {args.seed}')
    print(args.out.read_text())

if __name__=='__main__':
    main()
