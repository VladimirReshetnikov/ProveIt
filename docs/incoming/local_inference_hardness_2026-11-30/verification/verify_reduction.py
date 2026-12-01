#!/usr/bin/env python3
"""Exact rational finite checks for the local marginal reduction.

This program is a reproducible algebraic sanity check, not a replacement for
the general proof and not a Lean verification.  It uses only Python's standard
library and does not assume, prove, or test the repository circuit lower bound.
"""

from fractions import Fraction as F
from random import Random
from math import factorial
from pathlib import Path
import argparse
import json


def add(a, b, h):
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
            for i in range(h + 1)]


def mul(a, b, h):
    out = [F(0)] * (h + 1)
    for i, x in enumerate(a[:h + 1]):
        if x:
            for j, y in enumerate(b[:h + 1 - i]):
                if y:
                    out[i + j] += x * y
    return out


def divide(a, b, h):
    assert b[0] != 0, "The series divisor must be a unit."
    out = []
    for k in range(h + 1):
        rhs = a[k] if k < len(a) else F(0)
        rhs -= sum(b[i] * out[k-i] for i in range(1, min(k, len(b)-1)+1))
        out.append(rhs / b[0])
    return out


def permanent_linear(base, direction):
    """Return exact coefficients of per(base + t*direction), subset DP."""
    n = len(base)
    assert len(direction) == n
    dp = {0: [F(1)]}
    for i in range(n):
        nxt = {}
        for mask, p in dp.items():
            for j in range(n):
                if mask & (1 << j):
                    continue
                q = [F(0)] * (i + 2)
                for k, value in enumerate(p):
                    q[k] += value * base[i][j]
                    q[k+1] += value * direction[i][j]
                key = mask | (1 << j)
                nxt[key] = add(nxt.get(key, []), q, i+1)
        dp = nxt
    return dp[(1 << n)-1]


def permanent(matrix):
    n = len(matrix)
    return permanent_linear(matrix, [[F(0)]*n for _ in range(n)])[0]


def balanced(x, z):
    n = len(x)
    r = [sum(row) for row in x]
    c = [sum(x[i][j] for i in range(n)) for j in range(n)]
    s = sum(r)
    return ([list(row) + [F(0), -r[i]] for i, row in enumerate(x)]
            + [[F(0)]*n + [F(z), -F(z)],
               [-v for v in c] + [-F(z), s+F(z)]])


def symmetrize(c, odd=False):
    k = len(c)
    d = [[F(0)]*(2*k) for _ in range(2*k)]
    for i in range(k):
        for j in range(k):
            d[i][k+j] = c[i][j]
            d[k+j][i] = c[i][j]
    if odd:
        d = [row+[F(0)] for row in d] + [[F(0)]*(2*k+1)]
    return d


def deleted(matrix, i, j):
    return [[matrix[a][b] for b in range(len(matrix)) if b != j]
            for a in range(len(matrix)) if a != i]


def recover_partition(direction, off_diagonal_only=False):
    """Recover P via exact marginals, log derivative, and its known P(0)."""
    n = len(direction)
    base = [[F(1, n)]*n for _ in range(n)]
    p = permanent_linear(base, direction)
    h = n-1
    logderivative = [F(0)] * n
    marginal_identity_checks = 0
    for i in range(n):
        for j in range(n):
            if off_diagonal_only and i == j:
                assert direction[i][i] == 0
                continue
            aij = [F(1,n), direction[i][j]]
            minor = permanent_linear(deleted(base,i,j), deleted(direction,i,j))
            marginal = divide(mul(aij, minor, h), p, h)
            term = divide(marginal, aij, h)
            for k in range(n):
                logderivative[k] += direction[i][j] * term[k]
            assert marginal[0] == F(1,n)
            marginal_identity_checks += 1
    expected = divide([(k+1)*p[k+1] for k in range(n)], p, h)
    assert logderivative == expected
    recovered = [F(factorial(n), n**n)]
    for k in range(n):
        recovered.append(sum(logderivative[j]*recovered[k-j]
                             for j in range(k+1))/F(k+1))
    assert recovered == p
    return p, marginal_identity_checks


def sqrt_unit(q, n):
    assert q[0] == 1
    p = [F(1)]
    for k in range(1,n+1):
        p.append((q[k] - sum(p[i]*p[k-i] for i in range(1,k)))/2)
    return p


def evaluate(p, x):
    result = F(0)
    for value in reversed(p):
        result = result*x+value
    return result


def solve_unique(rows, rhs, n):
    """Exact elimination for a consistent tall system of full column rank."""
    a = [list(row)+[b] for row,b in zip(rows,rhs)]
    pivot_row = 0
    pivots = []
    for col in range(n):
        row = next(i for i in range(pivot_row,len(a)) if a[i][col])
        a[pivot_row],a[row] = a[row],a[pivot_row]
        scale = a[pivot_row][col]
        a[pivot_row] = [v/scale for v in a[pivot_row]]
        for i in range(len(a)):
            if i != pivot_row and a[i][col]:
                scale = a[i][col]
                a[i] = [x-scale*y for x,y in zip(a[i],a[pivot_row])]
        pivots.append((col,pivot_row))
        pivot_row += 1
    assert all(not any(row[:n]) and row[n]==0 for row in a[n:])
    solution = [F(0)]*n
    for col,row in pivots:
        solution[col] = a[row][n]
    return solution


def reconstruct_from_log_samples(p):
    """Recover a degree-at-most-N P from P(0) and 2N-1 log derivatives."""
    n = len(p)-1
    derivative = [(k+1)*p[k+1] for k in range(n)]
    rows, rhs = [], []
    for j in range(1,2*n):
        x = F(j)
        value = evaluate(p,x)
        assert value != 0
        r = evaluate(derivative,x)/value
        rows.append([k*x**(k-1)-r*x**k for k in range(1,n+1)])
        rhs.append(r*p[0])
    recovered = [p[0]]+solve_unique(rows,rhs,n)
    assert recovered == p
    return recovered


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    rng = Random(20261130)
    checks = {
        "balanced_gadget_instances": 0,
        "partition_reconstruction_instances": 0,
        "marginal_constant_checks": 0,
        "symmetric_even_padding_instances": 0,
        "symmetric_odd_padding_instances": 0,
        "square_root_reconstruction_instances": 0,
        "rational_interpolation_reconstruction_instances": 0,
    }
    # The original n+2 balanced gadget, including negative entries in X.
    for n in range(1,5):
        for rep in range(3):
            x = [[F(rng.randint(-3,3)) for _ in range(n)] for _ in range(n)]
            vals = []
            for z in (-1,1):
                c = balanced(x,z)
                assert all(sum(row)==0 for row in c)
                assert all(sum(row[j] for row in c)==0 for j in range(n+2))
                p, count = recover_partition(c)
                vals.append(p[-1])
                assert p[-1] == permanent(c)
                checks["partition_reconstruction_instances"] += 1
                checks["marginal_constant_checks"] += count
            assert sum(vals)/4 == permanent(x)
            checks["balanced_gadget_instances"] += 1
    # Symmetric, zero-diagonal tangent matrices, at even and odd sizes.
    for n in (1,2):
        x = [[F(rng.randint(-2,2)) for _ in range(n)] for _ in range(n)]
        for odd in (False,True):
            vals = []
            for z in (-2,-1,0,1,2):
                c = balanced(x,z)
                d = symmetrize(c,odd)
                N = len(d)
                assert all(d[i][i] == 0 for i in range(N))
                assert all(d[i][j] == d[j][i] for i in range(N) for j in range(N))
                assert all(sum(row)==0 for row in d)
                u = [[F(1,N)]*N for _ in range(N)]
                p = permanent_linear(u,d)
                top = p[N-1]*N if odd else p[N]
                assert top == permanent(c)**2
                vals.append(top)
                if z == 1 and n == 1:
                    recovered, count = recover_partition(d, off_diagonal_only=True)
                    assert recovered == p
                    checks["partition_reconstruction_instances"] += 1
                    checks["marginal_constant_checks"] += count
            z4 = (vals[0]-4*vals[1]+6*vals[2]-4*vals[3]+vals[4])/24
            assert z4/4 == permanent(x)**2
            key = "symmetric_odd_padding_instances" if odd else "symmetric_even_padding_instances"
            checks[key] += 1
    # Formal square root with the sign fixed by per(I)=1.
    for n in range(1,6):
        for rep in range(4):
            y = [[F(rng.randint(-3,3)) for _ in range(n)] for _ in range(n)]
            identity = [[F(i==j) for j in range(n)] for i in range(n)]
            p = permanent_linear(identity,y)
            q = mul(p,p,2*n)
            recovered = sqrt_unit(q,n)
            assert recovered == p
            assert recovered[n] == permanent(y)
            checks["square_root_reconstruction_instances"] += 1
    # The generic-rational reconstruction does not evaluate at t=0.
    # Scaling keeps these numerical sample matrices positive, hence P(j)>0.
    for n in range(1,5):
        x = [[F(rng.randint(-3,3)) for _ in range(n)] for _ in range(n)]
        c = balanced(x,1)
        for symmetric in (False,True):
            d = symmetrize(c) if symmetric else c
            N = len(d)
            scale = F(1,100*N**3)
            d = [[scale*v for v in row] for row in d]
            u = [[F(1,N)]*N for _ in range(N)]
            p = permanent_linear(u,d)
            reconstruct_from_log_samples(p)
            checks["rational_interpolation_reconstruction_instances"] += 1
    report = {
        "status": "all exact rational checks passed",
        "seed": 20261130,
        "arithmetic": "Python fractions.Fraction; no floating point",
        "scope": "Finite algebraic checks, not a formal proof or a verification of source lower bounds",
        "checks": checks,
    }
    text = json.dumps(report, indent=2)
    if args.output:
        args.output.write_text(text+"\n")
    print(text)


if __name__ == "__main__":
    main()
