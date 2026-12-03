#!/usr/bin/env python3
"""Finite regression tests, not a formal proof of the asymptotic results.

The exact checks use Python's standard library. The optional numerical
common-factor test uses numpy and scipy if installed.
"""
from fractions import Fraction
from itertools import permutations, product
from math import factorial, prod
import json
import random
from pathlib import Path


def compositions(total, count):
    if count == 1:
        yield (total,)
        return
    for v in range(total + 1):
        for tail in compositions(total - v, count - 1):
            yield (v,) + tail


def hermite(n, x):
    if n == 0:
        return 1
    prev, cur = 1, x
    for j in range(1, n):
        prev, cur = cur, x * cur - j * prev
    return cur


def permanent(A):
    n = len(A)
    return sum(prod(A[i][p[i]] for i in range(n)) for p in permutations(range(n)))


def grouped_digits(M, a):
    """R_{k,s} from the multigraph formula, with signed integer digits."""
    n = len(M)
    scale = factorial(n)
    R = {(k, s): 0 for k in range(n + 1) for s in range(2*k + 1)}
    flat = sum((list(row) for row in M), [])
    for k in range(n+1):
        for E in compositions(k, n*n):
            if any(e and not m for e, m in zip(E, flat)):
                continue
            degrees = [sum(E[i*n+j] for j in range(n)) for i in range(n)]
            degrees += [sum(E[i*n+j] for i in range(n)) for j in range(n)]
            active = [v for v in degrees if v]
            s = len(active)
            denom = prod(factorial(e) for e in E)
            assert scale % denom == 0
            coeff = scale//denom * (-1)**s
            coeff *= prod(m**e for m,e in zip(flat,E))
            coeff *= prod(hermite(v-1,a) for v in active)
            R[k,s] += coeff
    return R


def diagonal_oracle(diag, a):
    """Independent bivariate-factorization check: normalized coefficients
    multiply across independent pairs. Each positive local Taylor degree j
    contributes x^j H_{j-1}(a)^2/j! times q^2.
    """
    n = len(diag)
    P = {(0,0): Fraction(1)}
    for x in diag:
        N = {}
        for (k,s), v in P.items():
            for j in range(n-k+1):
                key = (k+j,s+(2 if j else 0))
                f = Fraction(x**j * hermite(j-1,a)**2, factorial(j)) if j else Fraction(1)
                N[key] = N.get(key,0) + v*f
        P = N
    return {(k,s): factorial(n)*P.get((k,s),0) for k in range(n+1) for s in range(2*k+1)}


def nearest(x):
    # All intended tests are strictly more than 1/4 away from half-integers.
    return (2*x.numerator+x.denominator)//(2*x.denominator)


def digit_decode(U, q, t, n):
    out = {}
    for k in range(n+1):
        for s in range(2*k+1):
            v = t**k*q**s
            digit = nearest(U/v)
            out[k,s] = digit
            U -= digit*v
    return out


def main():
    rng = random.Random(20261202)
    checks = {"matching_coefficients": 0, "diagonal_factorizations": 0,
              "robust_signed_digit_decodings": 0, "permanent_mod_Q": 0,
              "explicit_parameter_inequalities": 0}
    for n in range(1,5):
        for _ in range(6):
            A = [[rng.randrange(-2,4) for _ in range(n)] for _ in range(n)]
            for a in [0,3]:
                R = grouped_digits(A,a)
                assert R[n,2*n] == factorial(n)*permanent(A)
                checks["matching_coefficients"] += 1
        for _ in range(4):
            diag = [rng.randrange(-3,5) for _ in range(n)]
            A = [[diag[i] if i == j else 0 for j in range(n)] for i in range(n)]
            a = rng.randrange(-3,5)
            assert grouped_digits(A,a) == diagonal_oracle(diag,a)
            checks["diagonal_factorizations"] += 1
        for _ in range(5):
            A = [[rng.randrange(2) for _ in range(n)] for _ in range(n)]
            Q = 2**(n*n)
            M = [[Q+x for x in row] for row in A]
            R = grouped_digits(M, 10*n*n)
            assert R[n,2*n] == factorial(n)*permanent(M)
            assert permanent(M) % Q == permanent(A)
            checks["permanent_mod_Q"] += 1
            # A manageable dyadic model of the digit-separation inequalities.
            # These are not evaluations of the actual Gaussian probability.
            H = max(abs(x) for x in R.values())
            B = H.bit_length()+10
            q = Fraction(1,2**B)
            t = Fraction(1,2**((2*n+2)*B))
            vmin = t**n*q**(2*n)
            U = sum(R[k,s]*t**k*q**s for k,s in R)
            err = vmin/1024
            qerr = err/(2**(B+10)*(n+1)**3)
            for sign in [-1,1]:
                assert digit_decode(U+sign*err,q+sign*qerr,t,n) == R
                checks["robust_signed_digit_decodings"] += 1
    # Verify the integer exponent inequalities used in the bit proof, across
    # a wide finite range. The manuscript proves them for all n >= 2.
    for n in range(2,1001):
        assert -1000*n**5+200*n**5+2*n < -100*n**4
        assert n*n+3*n+1-1000*n**5+3*n*n*(n+1)+200*n**5 < -2*n-10
        # log2(1+D0*d*H) <= 20 n^3 + 10 n^2 (coarse)
        assert 20*n**3+10*n*n-3000*n**6 < -1000*n**6-200*n**5-2*n-4
        checks["explicit_parameter_inequalities"] += 3
    result = {"exact_checks":checks,"all_exact_checks_passed": True}
    try:
        import numpy as np
        from scipy.special import roots_hermitenorm, ndtr
        n=2; d=2*n
        columns=[(s,k) for s in range(2,d+1) for k in range(d-s+1)]
        lam=np.array([.15,.35,.6,.95,1.5,2.4])
        z,w=roots_hermitenorm(256)
        w=w/np.sqrt(2*np.pi)
        mat=[]
        for l in lam:
            x=l*z; phi=np.exp(-x*x/2)/np.sqrt(2*np.pi); Phi=ndtr(x)
            mat.append([np.dot(w,x**k*phi**s*Phi**(d-s)) for s,k in columns])
        mat=np.array(mat)
        target=np.zeros(len(columns));target[-1]=1
        filt=np.linalg.solve(mat.T,target)
        err=float(np.linalg.norm(mat.T@filt-target,np.inf))
        formula=(2*np.pi)**(-d/2)/np.sqrt(1+d*lam**2)
        last_error=float(np.max(np.abs(mat[:,-1]-formula)))
        assert err<1e-7 and last_error<1e-8
        result["numerical_common_factor_example"]={"dimension":d,"lambda":lam.tolist(),"basis":columns,"matrix_condition_2":float(np.linalg.cond(mat)),"filter_residual_inf":err,"last_column_quadrature_error":last_error,"note":"Floating-point illustration only; not proof of independence or conditioning in general."}
    except ImportError:
        result["numerical_common_factor_example"]={"status":"skipped (optional numpy/scipy missing)"}
    dest=Path(__file__).resolve().parent.parent/'verification'/'checks.json'
    dest.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':
    main()
