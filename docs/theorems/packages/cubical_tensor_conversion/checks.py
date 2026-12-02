#!/usr/bin/env python3
"""Numerical and exact finite checks for paper.tex (Python standard library only).

These are regression checks, not a proof about arbitrary spectral points.
Run: python3 checks.py
"""
from itertools import combinations
from math import sqrt, log2, exp2
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parent

def edges(d, mask):
    return [(x, x ^ mask) for x in range(1 << d) if x < (x ^ mask)]

def cuts_check(d):
    n, N = 1 << d, 1 << (d-1)
    ec = [e for i in range(d) for e in edges(d, 1 << i)]
    ea = edges(d, n-1)
    # Fix the membership of vertex 0, using complement symmetry.
    # For q=2, compare log ratios by cross-multiplying integer powers.
    Qdim = 1 << N
    L = len(ec)
    best_num = N * Qdim + (d-1)*N
    checked = 0
    for cut in range(2, 1 << n, 2):
        cross = lambda e: ((cut >> e[0]) ^ (cut >> e[1])) & 1
        c, m = sum(map(cross, ec)), sum(map(cross, ea))
        assert c >= 1 and c >= m
        u, t = L + (Qdim-1)*c, 1 << m
        assert u >= t
        if m:
            assert u**N >= best_num**m  # exact cut rate lower bound
        checked += 1
    c, m = N, N
    assert L + (Qdim-1)*c == best_num
    return checked, log2(best_num)/N

def check_quadratic(d, squared_distance):
    means = {A: sum(squared_distance(x,y) for x,y in edges(d,A))
                for A in range(1,1<<d)}
    for A, D in means.items():
        assert D <= sum(means[1<<i] for i in range(d) if A>>i&1)
    for A, B in combinations(means,2):
        if not A&B:
            assert means[A|B] <= means[A]+means[B]

def metric_checks():
    rng = Random(20261201)
    count = 0
    for d in range(2,7):
        n = 1<<d
        for _ in range(15):
            coords = [tuple(rng.randrange(-10,11) for _ in range(4)) for _ in range(n)]
            check_quadratic(d,lambda x,y:sum((a-b)**2 for a,b in zip(coords[x],coords[y])))
            # Weighted star metric, a CAT(0) tree with integer edge lengths.
            leaves = [rng.randrange(1,12) for _ in range(n)]
            check_quadratic(d,lambda x,y:0 if x==y else (leaves[x]+leaves[y])**2)
            count += 2
        sides = [i+1 for i in range(d)]
        check_quadratic(d,lambda x,y:sum(s*s for i,s in enumerate(sides) if (x^y)>>i&1))
        for A in range(1,1<<d):
            vals = [sum(s*s for i,s in enumerate(sides) if (x^y)>>i&1) for x,y in edges(d,A)]
            assert len(set(vals))==1
        count += 1
    return count

def parameters(b,a):
    d=len(b); N=1<<(d-1); B=sum(1/v for v in b)
    h={A:sqrt(sum(1/b[i]**2 for i in range(d) if A>>i&1)) for A in a}
    C=N*sum(a[A]*h[A] for A in a)
    lam=[N/C*sum(a[A]/(b[i]**2*h[A]) for A in a if A>>i&1) for i in range(d)]
    assert abs(sum(lam)-1)<1e-12
    return N,B,C,lam

def logsumexp2(values):
    m=max(values)
    return m+log2(sum(exp2(v-m) for v in values))

def entropy_check():
    b=[1,2,4]; a={0b001:1,0b011:2,0b111:3}
    N,B,C,lam=parameters(b,a)
    H=-sum(p*log2(p) for p in lam)
    coefficient=B*(log2(N)+H)/C
    kappa=sum(log2(p)/v for p,v in zip(lam,b))/B
    rows=[]
    for Q in [32,128,512,2048,8192]:
        y=[1/B+(log2(p)-kappa)/Q for p in lam]
        assert min(y)>0 and abs(sum(v/w for v,w in zip(y,b))-1)<1e-12
        g=N*sum(w*sqrt(sum((y[i]/b[i])**2 for i in range(len(b)) if A>>i&1)) for A,w in a.items())
        numerator=log2(N)+logsumexp2([Q*v for v in y])
        # Compute the entropy correction stably, without subtracting two rates.
        scaled=(numerator-Q*g/C)/g
        rows.append((Q,scaled))
    assert abs(rows[-1][1]-coefficient)<1e-4
    return lam, coefficient, rows

def table():
    rows=[]
    for d in [4,8,12,16,20,24]:
        N=1<<(d-1); lo=1/sqrt(d); hi=lo+sqrt(d)*log2(d*N)/N
        rows.append((d,1<<d,1/d,lo,hi))
    header = r"\begin{tabular}{rrrrr}" + "\n" + r"\toprule" + "\n" + r"$d$ & parties & routing & lower rate & Euclidean upper\\" + "\n" + r"\midrule" + "\n"
    body = ''.join(f'{d} & {k:,} & {r:.6f} & {lo:.6f} & {hi:.6f} ' + r'\\' + '\n' for d,k,r,lo,hi in rows)
    footer = r"\bottomrule" + "\n" + r"\end{tabular}" + "\n"
    (ROOT/'table.tex').write_text(header+body+footer, encoding='utf-8')
    return rows

def main():
    lines=['Finite regression checks for The square-root law for switched tensor networks',
           'All squared-distance and cut tests use integer arithmetic.','']
    for d in [2,3,4]:
        n,r=cuts_check(d)
        lines.append(f'd={d}: {n:,} nontrivial cuts modulo complement passed; best cut rate = {r:.10f}')
    lines.append(f'{metric_checks()} Euclidean/weighted-star/orthotope maps passed every mask inequality.')
    lam,coef,rows=entropy_check()
    lines.extend(['',f'Anisotropic case b=(1,2,4), a_1=1, a_12=2, a_123=3:',
                  f'lambda = {lam}',f'Predicted entropy coefficient = {coef:.12f}',
                  'Q        Q*(Euclidean test ratio - 1/C)'])
    lines.extend(f'{Q:5d}    {v:.12f}' for Q,v in rows)
    lines.extend(['','Binary example table:','d    parties    routing        lower         upper'])
    lines.extend(f'{d:2d}   {n:8d}   {r:.9f}   {lo:.9f}   {hi:.9f}' for d,n,r,lo,hi in table())
    lines.append('\nPASS. These finite checks do not verify imported spectral-geometry theorems or construct local maps.')
    out='\n'.join(lines)+'\n'; print(out,end=''); (ROOT/'checks.txt').write_text(out,encoding='utf-8')

if __name__=='__main__': main()
