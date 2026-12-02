#!/usr/bin/env python3
"""Exact finite identity checks and illustrative phase-curve calculations.

No implementation of the assumed fast matrix-multiplication backend.
Only standard library; run without -O.
"""
import csv
import itertools
import math
import random
from pathlib import Path

HERE = Path(__file__).resolve().parent

def dot(x, y):
    return (x & y).bit_count() % 2

def mul(g, h):
    x, y, z = g
    X, Y, Z = h
    return x ^ X, y ^ Y, z ^ Z ^ dot(y, X)

def mm(A, B):
    return [[sum(a * b for a, b in zip(row, col)) for col in zip(*B)] for row in A]

def rep(g, d):
    x, y, z = g
    return [[(-1)**(z ^ dot(y, v)) if u == (v ^ x) else 0
             for v in range(d)] for u in range(d)]

def char(g, u, v):
    return (-1)**(dot(u, g[0]) ^ dot(v, g[1]))

def check_group(m):
    d = 2**m
    G = list(itertools.product(range(d), range(d), range(2)))
    q = len(G)
    I = list(itertools.product(range(d), repeat=2))
    R = {g: rep(g, d) for g in G}
    chars = {g: [char(g, u, v) for u, v in I] for g in G}
    for g, h in itertools.product(G, repeat=2):
        gh = mul(g, h)
        assert mm(R[g], R[h]) == R[gh]
        assert [a*b for a,b in zip(chars[g],chars[h])] == chars[gh]
        # Weighted column orthogonality of the full Fourier matrix.
        gram = sum(a*b for a,b in zip(chars[g],chars[h]))
        gram += d*sum(R[g][i][j]*R[h][i][j] for i in range(d) for j in range(d))
        assert gram == (q if g == h else 0)
    rng = random.Random(20261202 + m)
    P, Q, S = 2, 3, 2
    A = {g:[[rng.randrange(-2,3) for _ in range(Q)] for _ in range(P)] for g in G}
    B = {g:[[rng.randrange(-2,3) for _ in range(S)] for _ in range(Q)] for g in G}
    C = {g:[[0]*S for _ in range(P)] for g in G}
    for g, h in itertools.product(G, repeat=2):
        T = mm(A[g], B[h]); dst = C[mul(g,h)]
        for i in range(P):
            for j in range(S): dst[i][j] += T[i][j]
    def F(X, r, c, rho, dim):
        Z = [[0]*(c*dim) for _ in range(r*dim)]
        for g in G:
            M = rho(g)
            for i in range(r):
                for j in range(c):
                    for u in range(dim):
                        for v in range(dim):
                            Z[i*dim+u][j*dim+v] += X[g][i][j]*M[u][v]
        return Z
    for t, (u,v) in enumerate(I):
        rho = lambda g, t=t: [[chars[g][t]]]
        assert mm(F(A,P,Q,rho,1),F(B,Q,S,rho,1)) == F(C,P,S,rho,1)
    rho = lambda g: R[g]
    assert mm(F(A,P,Q,rho,d),F(B,Q,S,rho,d)) == F(C,P,S,rho,d)
    # Exact inverse of the Fourier map via weighted transpose.
    for i in range(P):
        for j in range(S):
            vals = [sum(C[g][i][j]*chars[g][t] for g in G) for t in range(d*d)]
            big = [[sum(C[g][i][j]*R[g][u][v] for g in G) for v in range(d)] for u in range(d)]
            for g in G:
                num = sum(a*b for a,b in zip(vals,chars[g]))
                num += d*sum(big[u][v]*R[g][u][v] for u in range(d) for v in range(d))
                assert num == q*C[g][i][j]
    print(f"m={m}, |G|={q}: exact basis multiplication, Fourier orthogonality, rectangular convolution and inverse passed")

def h2(t):
    if t <= 0 or t >= 1: return 0.0
    return -(t*math.log2(t)+(1-t)*math.log2(1-t))

def I(m,t):
    x=2*t-1
    if abs(x)<.01:
        kl=sum(x**(2*n)/((2*n)*(2*n-1)) for n in range(1,8))
    elif abs(x)==1:
        kl=math.log(2)
    else:
        kl=((1+x)*math.log1p(x)+(1-x)*math.log1p(-x))/2
    return kl/((2*m+1)*math.log(2))

def threshold_obj(m,t):
    u=m*t/(2*m+1)
    return u-2*math.sqrt(u*I(m,t))

def excess(m,a,t):
    u=m*t/(2*m+1)
    return (max(0.,u-a)**2/(4*u) if u else 0.)-I(m,t)

def omega(a,b,c):
    x,y,z=sorted((a,b,c),reverse=True)
    return x+y+(max(0.,(x+y)*z-x*y)**2/(4*x*y*z) if z else 0.)

def sample_max(f, steps=40000):
    # Diagnostic, not a validated global optimizer. Grid plus local refinement.
    best=max(range(steps+1),key=lambda j:f(j/steps))
    lo=max(0.,(best-1)/steps); hi=min(1.,(best+1)/steps)
    for _ in range(70):
        a=(2*lo+hi)/3; b=(lo+2*hi)/3
        if f(a)<f(b): lo=a
        else: hi=b
    return max(((f(t),t) for t in [0.,.5,1.,best/steps,(lo+hi)/2]),key=lambda p:p[0])

def check_formula():
    rng=random.Random(379)
    for _ in range(3000):
        a,u=(rng.random()*2 for _ in range(2))
        expected=2*a+2*u+(max(0,u-a)**2/(4*u) if u else 0)
        assert math.isclose(omega(a+u,a+u,u),expected,rel_tol=1e-12,abs_tol=1e-12)
    # Test the threshold identity on a finite sample; the paper proves it exactly.
    for m in (1,5,6,17,64):
        for j in range(1001):
            t=j/1000
            c=threshold_obj(m,t)
            for a in (0.,.1,.2,.3,.4,.5):
                if abs(a-c)>1e-12:
                    assert (excess(m,a,t)>1e-12)==(a<c) or abs(excess(m,a,t))<1e-12
    print("Rectangular correction and sampled threshold identities passed (floating point diagnostics)")

def write_tables():
    with (HERE/'phase_thresholds.csv').open('w',newline='') as f:
        w=csv.writer(f)
        w.writerow(['m','s','typical_threshold','critical_threshold_approx','maximizing_high_degree_fraction_approx','all_high_lower_bound','scalar_convolution_exponent'])
        for m in (1,2,3,4,5,6,7,8,12,16,17,32,64,128,512):
            s=m/(2*m+1)
            ac,t=sample_max(lambda t:threshold_obj(m,t))
            # Stable log2(2^(2m)+2^(9m/4))/(2m+1).
            exp=(9*m/4+math.log2(1+2**(-m/4)))/(2*m+1)
            assert ac>=s/2-1e-12 and ac<s+1e-12
            if m<=5: assert math.isclose(ac,s/2,abs_tol=1e-10)
            else: assert ac>s/2
            w.writerow([m,*[f'{v:.12f}' for v in (s,s/2,ac,t,s-2*math.sqrt(s/(2*m+1)),exp)]])
    with (HERE/'phase_curves.csv').open('w',newline='') as f:
        w=csv.writer(f); w.writerow(['m','a','exponent_excess_approx','maximizing_high_degree_fraction_approx'])
        for m in (5,6,32,128):
            for j in range(101):
                a=j/200
                delta,t=sample_max(lambda t:excess(m,a,t),steps=4000)
                w.writerow([m,f'{a:.5f}',f'{delta:.12f}',f'{t:.12f}'])
    print('Wrote phase_thresholds.csv and phase_curves.csv (illustrative approximations, not certificates)')

if __name__=='__main__':
    for m in (1,2): check_group(m)
    check_formula()
    write_tables()
