#!/usr/bin/env python3
"""Finite exact checks for the orthogonal permanent lift.

This script does not establish the general theorem. All arithmetic is rational.
Two independent permanent implementations are used: integer-scaled Ryser for
whole matrices, and subset dynamic programming for the minor expansion.
"""
from fractions import Fraction as F
from itertools import combinations
from math import prod, lcm
import json
from pathlib import Path


def permanent_ryser(a):
    n = len(a)
    if n == 0:
        return F(1)
    den = [lcm(*(x.denominator for x in row)) for row in a]
    z = [[int(x * d) for x in row] for row, d in zip(a, den)]
    sums = [0] * n
    ans = 0
    prev = 0
    for j in range(1, 1 << n):
        gray = j ^ (j >> 1)
        changed = gray ^ prev
        col = changed.bit_length() - 1
        sign = 1 if gray & changed else -1
        for i in range(n):
            sums[i] += sign * z[i][col]
        ans += (-1 if (n - gray.bit_count()) & 1 else 1) * prod(sums)
        prev = gray
    return F(ans, prod(den))


def permanent_dp(a):
    n = len(a)
    dp = {0: F(1)}
    for row in a:
        nxt = {}
        for mask, value in dp.items():
            for j, x in enumerate(row):
                if not mask & (1 << j):
                    mask2 = mask | (1 << j)
                    nxt[mask2] = nxt.get(mask2, F(0)) + value * x
        dp = nxt
    return dp[(1 << n) - 1] if n else F(1)


def transpose(a):
    return [list(col) for col in zip(*a)]


def matmul(a, b):
    return [[sum((x*y for x,y in zip(row,col)), F(0))
             for col in zip(*b)] for row in a]


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def rotation(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def lift(q, c, s):
    m = len(q)
    return [[c*F(i == j) for j in range(m)] +
            [s*F(i == j) for j in range(m)] for i in range(m)] + \
           [[-s*q[i][j] for j in range(m)] +
            [c*q[i][j] for j in range(m)] for i in range(m)]


def fixed_spectrum(b, alpha):
    n = len(b)
    bt = transpose(b)
    return [[F(i == j) for j in range(n)] +
            [alpha*b[i][j] for j in range(n)] for i in range(n)] + \
           [[alpha*bt[i][j] for j in range(n)] +
            [F(i == j) for j in range(n)] for i in range(n)]


def layers(b):
    n = len(b)
    out = []
    for k in range(n+1):
        indices = list(combinations(range(n), k))
        total = F(0)
        for ii in indices:
            for jj in indices:
                minor = [[b[i][j] for j in jj] for i in ii]
                total += permanent_dp(minor)**2
        out.append(total)
    return out


def interpolate_leading(xs, ys):
    return sum((y/prod(x-z for j,z in enumerate(xs) if i != j)
                for i,(x,y) in enumerate(zip(xs,ys))), F(0))


def q_matrices(m):
    arbitrary = [[F(((i+2)*(j+3)+i-j) % 11 - 5, i+j+2)
                  for j in range(m)] for i in range(m)]
    orthogonal = eye(m)
    for i in range(m-1):
        c,s = rotation(F(i+1, i+3))
        g = eye(m)
        g[i][i] = g[i+1][i+1] = c
        g[i][i+1] = s
        g[i+1][i] = -s
        orthogonal = matmul(g, orthogonal)
    return [('arbitrary', arbitrary), ('orthogonal', orthogonal)]


def run():
    checks = []
    for m in (1, 2, 3):
        for kind, q in q_matrices(m):
            qper = permanent_ryser(q)
            assert qper == permanent_dp(q)
            cs = [rotation(F(j+1,40*(m+1))) for j in range(m+1)]
            ys = [(c*c-s*s)**2 for c,s in cs]
            assert len(set(ys)) == m+1
            lifts = [lift(q,c,s) for c,s in cs]
            layer_values = []
            for (c,s),b in zip(cs,lifts):
                assert permanent_ryser(b) == (c*c-s*s)**m*qper
                base = layers(b)
                assert layers(lift(q,-c,s)) == base
                assert layers(lift(q,c,-s)) == base
                assert layers(lift(q,s,c)) == base
                layer_values.append(base)
                if kind == 'orthogonal':
                    assert matmul(transpose(q),q) == eye(m)
                    assert matmul(transpose(b),b) == eye(2*m)
            # For k < 2m the coefficient of y^m vanishes exactly.
            for k in range(2*m):
                assert interpolate_leading(ys,[v[k] for v in layer_values]) == 0
            assert interpolate_leading(ys,[v[2*m] for v in layer_values]) == qper**2
            for alpha in (F(1,2),F(1),F(1,1000),F(-3,7)):
                vals = []
                for b, lv in zip(lifts,layer_values):
                    matrix = fixed_spectrum(b,alpha)
                    value = permanent_ryser(matrix)
                    assert value == sum((alpha**(2*k)*v for k,v in enumerate(lv)), F(0))
                    vals.append(value)
                    if kind == 'orthogonal':
                        n = len(matrix)
                        shifted = [[matrix[i][j]-F(i==j) for j in range(n)] for i in range(n)]
                        assert matmul(shifted,shifted) == [[alpha*alpha*F(i==j) for j in range(n)] for i in range(n)]
                        assert all(matrix[i][i] == 1 for i in range(n))
                        if alpha == 1:
                            projection = [[x/2 for x in row] for row in matrix]
                            assert matmul(projection,projection) == projection
                            assert all(projection[i][i] == F(1,2) for i in range(n))
                            assert sum(projection[i][i] for i in range(n)) == n//2
                recovered = interpolate_leading(ys,vals)/alpha**(4*m)
                assert recovered == qper*qper
                checks.append({'m':m,'kind':kind,'alpha':str(alpha),
                               'samples':m+1,'matrix_order':4*m,
                               'permanent_Q':str(qper),'recovered_square':str(recovered),
                               'passed':True})
    report = {'status':'PASS','arithmetic':'exact fractions',
              'scope':'Finite diagnostics only; not a formal proof.',
              'independent_permanent_algorithms':['integer-scaled Ryser','subset dynamic programming'],
              'identities_checked':['per B = (c^2-s^2)^m per Q',
                 'minor-square expansion for per [[I,alpha B],[alpha B^T,I]]',
                 'layer invariance under c sign, s sign, and c/s swap',
                 'vanishing lower-layer top interpolation coefficient',
                 'top coefficient alpha^(4m) per(Q)^2',
                 'exact orthogonality and fixed-spectrum polynomial identity',
                 'at alpha=1: exact idempotence, diagonal 1/2, trace half the order'],
              'cases':checks,'case_count':len(checks)}
    path=Path(__file__).resolve().parents[1]/'checks'/'spectral_verification.json'
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'status':report['status'],'case_count':len(checks),'report':str(path)},indent=2))


if __name__ == '__main__':
    run()
