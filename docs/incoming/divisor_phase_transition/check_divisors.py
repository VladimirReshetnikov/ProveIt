#!/usr/bin/env python3
"""Finite-scale checks and exploratory coverage estimates (not a proof).

Python standard library only.  Model intervals enclose the infinite-stick
neighborhood for each sampled prefix, up to floating point arithmetic.
"""
import argparse
import csv
import math
import random
from pathlib import Path
from statistics import fmean


def factors(n):
    out = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            a = 0
            while n % p == 0:
                a += 1
                n //= p
            out.append((p, a))
        p = 3 if p == 2 else p + 2
    if n > 1:
        out.append((n, 1))
    return out


def divisors(fac):
    vals = [1]
    for p, a in fac:
        vals = [d * p**j for d in vals for j in range(a+1)]
    return sorted(vals)


def integer_tests():
    for n in range(2, 401):
        f, g = factors(n), factors(n+1)
        d, e = divisors(f), divisors(g)
        prod = sorted(a*b for a in d for b in e)
        assert len(prod) == len(set(prod))
        assert prod == divisors(factors(n*(n+1)))
        # Using repeated copies of prime factors produces precisely the
        # support of all divisors, but not the uniform divisor law.
        multiset_subsets = {1}
        for p, a in f:
            for _ in range(a):
                multiset_subsets |= {p*j for j in multiset_subsets}
        assert multiset_subsets == set(d)
    print('Integer identities: 399 consecutive pairs passed.')


def subset_sums(weights):
    out = [0.0]
    for w in weights:
        out += [x+w for x in out]
    return sorted(out)


def prefix(rng, k):
    weights = []
    residual = 1.0
    for _ in range(k):
        u = rng.random()
        weights.append(residual*u)
        residual *= 1-u
    assert abs(math.fsum(weights)+residual-1) < 1e-12
    return weights, residual


def coverage(sorted_points, epsilon, tail=0.0):
    """Length of union of [s-eps,s+tail+eps] intersected with [0,1]."""
    right = 0.0
    total = 0.0
    for x in sorted_points:
        lo = max(0.0, x-epsilon)
        hi = min(1.0, x+tail+epsilon)
        if hi > right:
            total += max(0.0, hi-max(lo, right))
            right = hi
    return min(1.0, total)


def model_rows(rng, k, trials, epsilons):
    data = {(typ,e): [[], []] for typ in ('single','product') for e in epsilons}
    for _ in range(trials):
        w, r = prefix(rng, k)
        v, s = prefix(rng, k)
        one = subset_sums(w)
        two = subset_sums([x/2 for x in w+v])
        for typ, points, tail in (('single', one, r), ('product',two,(r+s)/2)):
            for e in epsilons:
                lo, hi = coverage(points,e), coverage(points,e,tail)
                assert lo <= hi + 1e-10
                data[typ,e][0].append(lo)
                data[typ,e][1].append(hi)
    for (typ,e),(lo,hi) in data.items():
        yield ('GEM prefix',typ,f'k={k}',trials,e,fmean(lo),fmean(hi))


def arithmetic_rows(rng, cap, trials, epsilons):
    data = {(typ,e): [] for typ in ('single','product') for e in epsilons}
    for _ in range(trials):
        n = rng.randint(2, cap)
        d = divisors(factors(n))
        e = divisors(factors(n+1))
        logn, lognext = math.log(n), math.log(n+1)
        one = sorted(math.log(a)/logn for a in d)
        two = sorted((math.log(a)+math.log(b))/(logn+lognext) for a in d for b in e)
        for typ, points in (('single',one),('product',two)):
            for radius in epsilons:
                data[typ,radius].append(coverage(points,radius))
    for (typ,e),v in data.items():
        m = fmean(v)
        yield ('integer sample',typ,f'X={cap}',trials,e,m,m)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed',type=int,default=20261130)
    parser.add_argument('--sticks',type=int,default=8)
    parser.add_argument('--model-trials',type=int,default=40)
    parser.add_argument('--integer-trials',type=int,default=1200)
    parser.add_argument('--output',type=Path,default=Path('coverage_experiment.csv'))
    a = parser.parse_args()
    rng = random.Random(a.seed)
    integer_tests()
    eps = (0.02,0.005,0.001)
    rows = list(model_rows(rng,a.sticks,a.model_trials,eps))
    for cap in (10_000,1_000_000):
        rows += list(arithmetic_rows(rng,cap,a.integer_trials,eps))
    with a.output.open('w',newline='') as f:
        writer=csv.writer(f)
        writer.writerow(['model','divisor_set','scale','samples','epsilon','sample_mean_lower','sample_mean_upper'])
        for model,typ,scale,trials,radius,lo,hi in rows:
            writer.writerow([model,typ,scale,trials,radius,f'{lo:.8f}',f'{hi:.8f}'])
    print(f'Wrote {len(rows)} exploratory rows to {a.output}.')
    print('GEM prefix lower/upper values bound finite-neighborhood coverage per draw,')
    print('not population means or statistical confidence intervals.')

if __name__ == '__main__':
    main()
