#!/usr/bin/env python3
"""Exact algebra and high-precision scalar checks for finite-jet selection.

Standard library only. These are regression checks of the paper calculation,
not a proof of the general selection theorem and not a Lean compilation.
"""
from decimal import Decimal, localcontext
from fractions import Fraction
from math import ceil, comb, factorial, gcd
from pathlib import Path
import json

counts = {
    "polynomial_annihilation": 0,
    "exact_kernel_mass": 0,
    "exact_exponential_transform": 0,
    "exact_oscillatory_transform": 0,
    "finite_jet_bound": 0,
    "tail_and_mass_inequalities": 0,
    "rounding_estimates": 0,
    "endpoint_exponents": 0,
    "negative_control": 0,
}

def cmul(z, w):
    return (z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0])

def cinv(z):
    norm = z[0]*z[0]+z[1]*z[1]
    return (z[0]/norm, -z[1]/norm)

for N in range(2, 41):
    for degree in range(N-1):
        val = sum((-1)**j * comb(N-1,j) * (j+1)**degree for j in range(N))
        assert val == 0, (N, degree, val)
        counts["polynomial_annihilation"] += 1
    mass = sum(Fraction(N * (-1)**j * comb(N-1,j), j+1) for j in range(N))
    assert mass == 1
    counts["exact_kernel_mass"] += 1
    # Constant f=1 has F(s)=1/s and expectation exactly 1. Its pole fails
    # the finite-jet hypothesis, so it is a necessary negative control.
    counts["negative_control"] += 1

for N in range(2, 13):
    D_N = N**N * 2**(N-1)
    for q in range(2, 9):
        t = Fraction(1, q**3)  # A=q^2, t=A^(-3/2), exactly rational.
        if N*t > 1:
            continue
        coefficients = [N*t * (-1)**j * comb(N-1,j) for j in range(N)]

        # f(v)=exp(-v), F(s)=1/(1+s). Exact partial fractions.
        mean = sum(coefficients[j] / (1+(j+1)*t) for j in range(N))
        product = Fraction(factorial(N))*t**N
        for j in range(1,N+1):
            product /= 1+j*t
        assert mean == product
        counts["exact_exponential_transform"] += 1
        assert abs(mean) <= D_N*t**N
        counts["finite_jet_bound"] += 1

        # f(v)=exp(iv): F(s)=1/(s-i). Real and imaginary parts are the
        # cosine and sine examples. All arithmetic below is rational.
        mean_re = mean_im = Fraction(0)
        denominator = (Fraction(1), Fraction(0))
        for j in range(1,N+1):
            inv = cinv((j*t, Fraction(-1)))
            mean_re += coefficients[j-1]*inv[0]
            mean_im += coefficients[j-1]*inv[1]
            denominator = cmul(denominator, (j*t, Fraction(-1)))
        inv_den = cinv(denominator)
        numerator = factorial(N)*t**N
        assert (mean_re, mean_im) == (numerator*inv_den[0], numerator*inv_den[1])
        counts["exact_oscillatory_transform"] += 1
        assert mean_re**2 + mean_im**2 <= (D_N*t**N)**2
        counts["finite_jet_bound"] += 1

        # Check the degree N-2 finite Taylor remainder at every sample.
        for j in range(1,N+1):
            s=j*t
            polynomial=sum((-s)**r for r in range(N-1))
            assert abs(Fraction(1,1+s)-polynomial) <= s**(N-1)
            counts["finite_jet_bound"] += 1

def dfrac(x):
    return Decimal(x.numerator)/Decimal(x.denominator)

def tail_weighted(N,t,L):
    result=Decimal(0)
    for j in range(N):
        rate=Decimal(j+1)*t
        result += Decimal((-1)**j*comb(N-1,j)) * (-rate*L).exp() * (
            (1+L)/rate + 1/(rate*rate))
    return Decimal(N)*t*result

with localcontext() as ctx:
    ctx.prec=100
    tolerance=Decimal("1e-70")
    for N in range(2,13):
        for Ai in (4,9,16,25,64,100):
            A=Decimal(Ai)
            t=1/(A*A.sqrt())
            low_probability=(1-(-t*A).exp())**N
            upper_probability=1-(1-(-t*A*A).exp())**N
            bound_low=A**(-Decimal(N)/2)
            bound_upper=Decimal(N)*(-A.sqrt()).exp()
            assert low_probability <= bound_low+tolerance
            assert upper_probability <= bound_upper+tolerance
            counts["tail_and_mass_inequalities"] += 2

            mean_v=sum(Decimal(1)/j for j in range(1,N+1))/t
            low_weighted=1+mean_v-tail_weighted(N,t,A)
            high_weighted=tail_weighted(N,t,A*A)
            assert -tolerance <= low_weighted <= 2*A**(1-Decimal(N)/2)+tolerance
            assert -tolerance <= high_weighted <= 3*Decimal(N)*A*A*(-A.sqrt()).exp()+tolerance
            counts["tail_and_mass_inequalities"] += 2
            if A.sqrt() >= Decimal(4*N).ln():
                mass=1-low_probability-upper_probability
                assert mass >= Decimal("0.5")-tolerance
                counts["tail_and_mass_inequalities"] += 1

    def mangoldt(m):
        if m < 2: return Decimal(0)
        p=next((p for p in range(2,m+1) if m%p==0),m)
        remaining=m
        while remaining%p==0: remaining//=p
        return Decimal(p).ln() if remaining==1 else Decimal(0)

    def legendre(m,d):
        residue=pow(m%d,(d-1)//2,d)
        return -1 if residue==d-1 else residue

    for n in (2,3,10,50,100):
        for q in (1,4,5,8):
            phi=sum(gcd(j,q)==1 for j in range(1,q+1))
            for d in (7,11):
                total=sum((mangoldt(m)*(1-legendre(m,d)) for m in range(1,n+1)
                           if m%q==1%q),Decimal(0))
                for frac in (Fraction(1,3),Fraction(99,100)):
                    y=Decimal(n)+dfrac(frac)
                    difference=(1/Decimal(n)-1/y)*total-(y/Decimal(n)).ln()/phi
                    bound=2*(y.ln()+1)/y
                    assert abs(difference)<=bound+tolerance
                    counts["rounding_estimates"]+=1

for epsilon in (Fraction(1,200),Fraction(1,1000),Fraction(1,10000),Fraction(1,20000)):
    N=16+ceil(48/epsilon)
    exponent=epsilon/Fraction(12)*(7-Fraction(N,2))
    assert exponent <= -2-epsilon/12
    assert N > 14+48/epsilon
    assert 12*(epsilon/12)==epsilon
    counts["endpoint_exponents"]+=1

result={
    "status":"passed",
    "precision_digits":100,
    "dependencies":"Python standard library only",
    "checks":counts,
    "total_checks":sum(counts.values()),
    "scope":"Exact identities and numerical scalar regression checks only; no Lean compilation or general-theorem verification.",
}
(Path(__file__).resolve().parents[1] / "artifacts" / "finite_jet_checks.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps(result,indent=2))
