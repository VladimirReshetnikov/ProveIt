#!/usr/bin/env python3
"""Finite consistency checks for the independent gamma/Poisson model.
Does not test the imported arithmetic theorem or prove the asymptotic laws.
Uses Python standard library only.
"""
import csv
import itertools
import math
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent

def cycle_type(p):
    seen = set()
    lengths = []
    for i in range(len(p)):
        if i in seen:
            continue
        j, k = i, 0
        while j not in seen:
            seen.add(j)
            j = p[j]
            k += 1
        lengths.append(k)
    return tuple(sorted(lengths))


def logsumexp(xs):
    mx = max(xs)
    return mx + math.log(math.fsum(math.exp(x-mx) for x in xs))


def log_survival(m, t):
    if t == 0:
        return 0.0
    z = math.log(t)
    return min(0.0, -t + logsumexp([j*z-math.lgamma(j+1) for j in range(m)]))


def rate(y):
    return y-1-math.log(y)


def root_bisect(f, lo, hi):
    assert f(lo) <= 0 <= f(hi)
    for _ in range(90):
        mid = (lo+hi)/2
        if f(mid) > 0:
            hi = mid
        else:
            lo = mid
    return (lo+hi)/2


def quantile(m,L):
    hi = max(2*m, 2*L, 1.0)
    while -log_survival(m,hi) < L:
        hi *= 2
    u = root_bisect(lambda t: -log_survival(m,t)-L, 0.0, hi)
    assert abs(log_survival(m,u)+L) < 5e-9*max(1,L)
    return u


def cdf_from_log_survival(log_s, count):
    if log_s >= 0:
        return 0.0
    # Stable for a huge count of very rare tails. log_s in range here.
    s = math.exp(log_s)
    if s >= 1:
        return 0.0
    return math.exp(count*math.log1p(-s))


def gamma_cdf(m,t):
    return -math.expm1(log_survival(m,t))


def phi(x):
    return 0.5*math.erfc(-x/math.sqrt(2))


def gumbel(x):
    return math.exp(-math.exp(-x))


def homogeneous_cdf(r,m,t):
    """Exact product formula evaluated in double precision, grouping equal rates.
    Scaled time t; class rates are products of 1,3,6,6,8.
    """
    logcdf=0.0
    lograre=0.0
    for nd in range(r+1):
        for ns in range(r-nd+1):
            for ne in range(r-nd-ns+1):
                h=nd+ns+ne
                a=3**nd*6**ns*8**ne
                multiplicity=math.comb(r,nd)*math.comb(r-nd,ns)*math.comb(r-nd-ns,ne)*2**ns
                z=log_survival(m,a*t)
                survival=math.exp(z)
                term=multiplicity*math.log1p(-survival) if survival<1 else -math.inf
                logcdf+=term
                if h==0 or (nd==1 and h==1):
                    lograre+=term
    return math.exp(logcdf),math.exp(lograre)


def main():
    expected={(1,1,1,1):1,(1,1,2):6,(2,2):3,(1,3):8,(4,):6}
    found=Counter(cycle_type(p) for p in itertools.permutations(range(4)))
    assert found==expected
    assert sum(found.values())==24
    print('S4 class census: PASS',dict(sorted(found.items())))
    # Exact combinatorial check of the two-change bound for S4 and general h>=3.
    for h in range(2,100):
        assert 2*3**(h-1)>=3*h
    for h in range(3,100):
        assert 3*2**(h-1)>=4*h
    print('Geometric rate inequalities (integer checks h<=99): PASS')
    cstar=1/rate(3)
    print(f'Critical constant = {cstar:.12f}')
    rows=[]
    for L in (10,25,50,100,250,500):
        r=round(math.exp(L))
        for s in (-1.0,0.0,1.0):
            m=max(1,round(cstar*L+s*math.sqrt(L)))
            u=quantile(m,L)
            hi=max(4,2+2*L/m)
            while rate(hi)<L/m:
                hi*=2
            y=root_bisect(lambda y: rate(y)-L/m,1.0,hi)
            h=1-1/y
            approximation=m*y-(0.5*math.log(m)+math.log((y-1)*math.sqrt(2*math.pi)))/h
            a=(u/3-m)/math.sqrt(m)
            a_limit=-s/(2*cstar**1.5)
            t=u/3  # x=0 in the fine-scale law
            second=cdf_from_log_survival(log_survival(m,3*t),r)
            primary=gamma_cdf(m,t)
            fine=primary*second
            target=phi(a_limit)*gumbel(0)
            rows.append((L,s,m,u,approximation,u-approximation,a,a_limit,fine,target,primary))
    with (HERE/'critical_window.csv').open('w',newline='') as f:
        w=csv.writer(f)
        w.writerow(['log_r','s','m','gamma_quantile','asymptotic_center','center_error','standardized_center','limiting_a','two_race_CDF_at_center','limiting_defective_CDF_at_center','primary_CDF_at_center'])
        w.writerows(rows)
    print('Critical-window examples (finite model; not arithmetic data):')
    for row in rows[-3:]:
        L,s,m,u,approx,err,a,al,fine,target,primary=row
        print(f'  log(r)={L}, s={s:+.0f}, m={m}, center error={err:+.4f}, a={a:+.4f} vs {al:+.4f}, F={fine:.5f} vs {target:.5f}')
    print('Homogeneous Poisson model: all-word vs rare-word CDF at secondary center')
    for r in (4,8,16,32):
        L=math.log(r)
        m=max(1,round(cstar*L))
        u=quantile(m,L)
        full,rare=homogeneous_cdf(r,m,u/3)
        assert 0<=full<=rare+1e-12<=1+1e-12
        assert rare>0
        print(f'  r={r:2d}, m={m:2d}: full={full:.10f}, two_race={rare:.10f}, gap={rare-full:.3g}')
    print('PASS: finite computations only; asymptotic proof is in paper.tex.')

if __name__=='__main__':
    main()
