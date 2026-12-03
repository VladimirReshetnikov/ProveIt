#!/usr/bin/env python3
"""Exact reference checks for finite_memory_complexity.tex.

Uses ordinary Fraction arithmetic and cubic reference multiplication.
It does not implement or benchmark the accepted fast asymptotic algorithms.
Run from any directory; --output defaults to ../verification/finite_memory.json.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import random

RNG = random.Random(20261202)
COUNTS = {}
ASSERTIONS = 0


def check(condition, description):
    global ASSERTIONS
    ASSERTIONS += 1
    if not condition:
        raise AssertionError(description)


def record(group):
    COUNTS[group] = COUNTS.get(group, 0) + 1


def zeros(n, m=None):
    if m is None:
        m = n
    return [[F(0) for _ in range(m)] for _ in range(n)]


def eye(n):
    a = zeros(n)
    for i in range(n):
        a[i][i] = F(1)
    return a


def trans(a):
    return [list(x) for x in zip(*a)]


def add(a, b):
    return [[x + y for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def scale(a, c):
    c = F(c)
    return [[c*x for x in ar] for ar in a]


def sub(a, b):
    return add(a, scale(b, -1))


def mul(a, b):
    n = len(a)
    k = len(b)
    m = len(b[0]) if k else 0
    if n:
        assert len(a[0]) == k
    c = zeros(n, m)
    for i in range(n):
        for j in range(k):
            x = a[i][j]
            if x:
                for l in range(m):
                    c[i][l] += x*b[j][l]
    return c


def power(a, k):
    out = eye(len(a))
    base = a
    while k:
        if k & 1:
            out = mul(out, base)
        base = mul(base, base)
        k //= 2
    return out


def inv(a):
    n = len(a)
    aug = [list(ar) + er for ar, er in zip(a, eye(n))]
    for j in range(n):
        p = next((i for i in range(j, n) if aug[i][j]), None)
        if p is None:
            raise ValueError("singular reference matrix")
        aug[j], aug[p] = aug[p], aug[j]
        pivot = aug[j][j]
        aug[j] = [v/pivot for v in aug[j]]
        for i in range(n):
            if i != j and aug[i][j]:
                x = aug[i][j]
                aug[i] = [v-x*w for v, w in zip(aug[i], aug[j])]
    return [ar[n:] for ar in aug]


def pivots(a):
    if not a:
        return []
    r = [list(ar) for ar in a]
    n, m = len(r), len(r[0])
    out = []
    i = 0
    for j in range(m):
        p = next((p for p in range(i, n) if r[p][j]), None)
        if p is None:
            continue
        r[i], r[p] = r[p], r[i]
        v = r[i][j]
        r[i] = [w/v for w in r[i]]
        for h in range(n):
            if h != i and r[h][j]:
                v = r[h][j]
                r[h] = [w-v*u for w, u in zip(r[h], r[i])]
        out.append(j)
        i += 1
        if i == n:
            break
    return out


def rank(a):
    return len(pivots(a))


def block(a, i, j, n, m):
    return [ar[j:j+m] for ar in a[i:i+n]]


def put(a, i, j, b):
    for h, br in enumerate(b):
        a[i+h][j:j+len(br)] = br


def diagonal_blocks(*blocks):
    sizes = [len(b) for b in blocks]
    a = zeros(sum(sizes))
    start = 0
    for b in blocks:
        put(a, start, start, b)
        start += len(b)
    return a


def randmat(n, m=None):
    if m is None:
        m = n
    return [[F(RNG.randint(-3, 3)) for _ in range(m)] for _ in range(n)]


def similarity(n):
    s = eye(n)
    if n > 1:
        for _ in range(2*n):
            i, j = RNG.sample(range(n), 2)
            c = F(RNG.choice([-2, -1, 1, 2]), RNG.choice([1, 1, 2]))
            s[i] = [x+c*y for x, y in zip(s[i], s[j])]
    return s, inv(s)


def factor(a):
    js = pivots(a)
    s = len(js)
    if not s:
        return [[] for _ in a], []
    u = [[ar[j] for j in js] for ar in a]
    rows = pivots(trans(u))
    intersection = [u[i] for i in rows]
    v = mul(inv(intersection), [a[i] for i in rows])
    check(mul(u, v) == a, "reference full-rank factorization")
    return u, v


def stable_core(a, k):
    n = len(a)
    ak = power(a, k)
    u, v = factor(ak)
    s = len(v)
    if s == 0:
        return {"rank": 0, "U": u, "L": [], "B": [],
                "projector": zeros(n), "drazin": zeros(n)}
    c = mul(v, u)
    l = mul(inv(c), v)
    b = mul(mul(l, a), u)
    proj = mul(u, l)
    d = mul(mul(u, inv(b)), l)
    d_alt = mul(mul(u, inv(mul(mul(v, a), u))), v)
    check(d == d_alt, "two Drazin factorization formulas")
    check(mul(l, u) == eye(s), "basis retraction")
    check(mul(a, u) == mul(u, b), "right core intertwining")
    check(mul(l, a) == mul(b, l), "left core intertwining")
    return {"rank": s, "U": u, "L": l, "B": b,
            "projector": proj, "drazin": d}


def poly(a, coefficients):
    n = len(a)
    out = zeros(n)
    for c in reversed(coefficients):
        out = add(mul(out, a), scale(eye(n), c))
    return out


def rational_matrix(a, p, q):
    return mul(poly(a, p), inv(poly(a, q)))


def scalar_poly(t, coefficients):
    out = F(0)
    for c in reversed(coefficients):
        out = out*t + c
    return out


def scalar_rational(t, p, q):
    return scalar_poly(t, p)/scalar_poly(t, q)


def first_two_coefficients(p, q):
    p0, q0 = F(p[0]), F(q[0])
    p1 = F(p[1]) if len(p) > 1 else F(0)
    q1 = F(q[1]) if len(q) > 1 else F(0)
    return p0/q0, (p1*q0-p0*q1)/(q0*q0)


def sparse_coefficients(*terms):
    out = [F(0)]*(1+max(d for d, c in terms))
    for d, c in terms:
        out[d] += F(c)
    return out


def nilpotent_blocks(n, k):
    out = zeros(n)
    start = 0
    while start < n:
        size = min(k, n-start)
        for j in range(size-1):
            out[start+j][start+j+1] = F(RNG.choice([1, 2]))
        start += size
    return out


def verify_stable_cores():
    for k in [2, 3, 4]:
        for n in [3, 4, 6, 7]:
            for r in sorted(set([0, 1, n//2, n])):
                persistent = eye(r)
                for j in range(r):
                    persistent[j][j] = F(2 if j < 2 else 3)
                    if j+1 < r:
                        persistent[j][j+1] = F(1)
                transient = nilpotent_blocks(n-r, k)
                canonical = diagonal_blocks(persistent, transient)
                change, change_inv = similarity(n)
                a = mul(mul(change, canonical), change_inv)
                expected_d = mul(mul(change,
                    diagonal_blocks(inv(persistent), zeros(n-r))), change_inv)
                expected_p = mul(mul(change,
                    diagonal_blocks(eye(r), zeros(n-r))), change_inv)
                core = stable_core(a, k)
                d, proj = core["drazin"], core["projector"]
                check(rank(power(a, k)) == r, "stabilized rank")
                check(rank(power(a, k+1)) == r, "rank equality")
                check(d == expected_d, "Drazin against conjugated reference")
                check(proj == expected_p, "projector against reference")
                check(mul(a, d) == mul(d, a), "Drazin commutation")
                check(mul(mul(d, a), d) == d, "Drazin outer-inverse identity")
                check(mul(power(a, k+1), d) == power(a, k),
                      "Drazin stabilized-power identity")
                check(mul(proj, proj) == proj, "idempotent projector")
                check(mul(a, d) == proj, "Drazin gives persistent projector")
                check(power(mul(a, sub(eye(n), proj)), k) == zeros(n),
                      "transient nilpotence")
                record("conjugated_stable_core_cases")
                functions = [
                    ([2, -3], [1]),
                    (sparse_coefficients((k, 1)), [1]),
                    (sparse_coefficients((0, 1), (1, 2), (2, 1), (k, 1)),
                     [1, 1]),
                    ([1], sparse_coefficients((0, 1), (k, -1))),
                ]
                for p, q in functions:
                    f0, f1 = first_two_coefficients(p, q)
                    reconstructed = add(scale(eye(n), f0), scale(a, f1))
                    if r:
                        b, u, l = core["B"], core["U"], core["L"]
                        middle = sub(rational_matrix(b, p, q),
                                     add(scale(eye(r), f0), scale(b, f1)))
                        reconstructed = add(reconstructed, mul(mul(u, middle), l))
                    check(reconstructed == rational_matrix(a, p, q),
                          "rational function reconstructed from core")
                    record("rational_core_function_cases")


def verify_triangular_and_nilpotent_gadgets():
    functions = [
        ([1], [1, F(-1, 4)]),
        ([3, 2, 0, 0, 1], [1]),
        ([1, 0, 0, 1], [1, 1]),
    ]
    for m in [1, 2, 3]:
        for r in [1, m]:
            x, y = randmat(r, m), randmat(m)
            lam = F(2)
            n = r+2*m
            a = zeros(n)
            put(a, 0, 0, scale(eye(r), lam))
            put(a, 0, r, x)
            put(a, r, r+m, y)
            a2 = power(a, 2)
            check(power(a, 3) == scale(a2, lam), "triangular power relation")
            check(rank(a2) == r, "triangular stable rank")
            core = stable_core(a, 2)
            check(core["drazin"] == scale(a2, 1/lam**3),
                  "triangular Drazin identity")
            check(core["projector"] == scale(a2, 1/lam**2),
                  "triangular projector identity")
            check(scale(block(core["drazin"], 0, r+m, r, m), lam**3)
                  == mul(x, y), "Drazin rectangular product recovery")
            for p, q in functions:
                f0, f1 = first_two_coefficients(p, q)
                coefficient = (scalar_rational(lam, p, q)-f0-lam*f1)/lam**2
                check(coefficient != 0, "nonzero divided difference")
                out = rational_matrix(a, p, q)
                check(scale(block(out, 0, r+m, r, m), 1/coefficient)
                      == mul(x, y), "rational triangular product recovery")
                record("triangular_function_gadgets")
    for d in [2, 3, 4]:
        for m in [1, 2, 3]:
            x, y = randmat(m), randmat(m)
            n = (d+1)*m
            a = zeros(n)
            put(a, 0, m, x)
            put(a, m, 2*m, y)
            for j in range(2, d):
                put(a, j*m, (j+1)*m, eye(m))
            check(power(a, d+1) == zeros(n), "nilpotent chain horizon")
            check(block(power(a, d), 0, d*m, m, m) == mul(x, y),
                  "nilpotent chain product")
            for p, q in [
                (sparse_coefficients((d, 1)), [1]),
                ([1], sparse_coefficients((0, 1), (d, -1))),
            ]:
                out = rational_matrix(a, p, q)
                check(block(out, 0, d*m, m, m) == mul(x, y),
                      "nilpotent rational-function recovery")
                record("nilpotent_function_gadgets")


def centering(m):
    q = m+1
    e = eye(m) + [[F(-1) for _ in range(m)]]
    f = [[F(i == j)-F(1, q) for j in range(q)] for i in range(m)]
    check(mul(f, e) == eye(m), "FE identity")
    check(all(sum(row) == 0 for row in f), "F kills constants")
    check(all(sum(e[i][j] for i in range(q)) == 0 for j in range(m)),
          "E has zero column sums")
    return e, f


def lift_by_sums(x):
    m, q = len(x), len(x)+1
    rs = [sum(row) for row in x]
    cs = [sum(x[i][j] for i in range(m)) for j in range(m)]
    total = sum(rs)
    out = zeros(q)
    for i in range(m):
        for j in range(m):
            out[i][j] = x[i][j]-rs[i]/q
        out[i][m] = -rs[i]/q
    for j in range(m):
        out[m][j] = -cs[j]+total/q
    out[m][m] = total/q
    return out


def recover_by_sums(a):
    q, m = len(a), len(a)-1
    cs = [sum(a[i][j] for i in range(q)) for j in range(q)]
    fa = [[a[i][j]-cs[j]/q for j in range(q)] for i in range(m)]
    return [[fa[i][j]-fa[i][m] for j in range(m)] for i in range(m)]


def hitting_from_fundamental(z):
    n = len(z)
    return [[F(n)*(z[j][j]-z[i][j]) if i != j else F(0)
             for j in range(n)] for i in range(n)]


def hitting_by_first_step(p):
    n = len(p)
    out = zeros(n)
    for target in range(n):
        ids = [i for i in range(n) if i != target]
        system = [[F(i == j)-p[i][j] for j in ids] for i in ids]
        times = mul(inv(system), [[F(1)] for _ in ids])
        for row, i in enumerate(ids):
            out[i][target] = times[row][0]
    return out


def verify_markov():
    for m in [1, 2, 3]:
        for trial in range(3):
            x, y = randmat(m), randmat(m)
            b = F(1)+sum(v*v for a in [x, y] for row in a for v in row)
            xp, yp = scale(x, 1/b), scale(y, 1/b)
            e, f = centering(m)
            q, n = m+1, 3*(m+1)
            lx, ly = lift_by_sums(xp), lift_by_sums(yp)
            check(lx == mul(mul(e, xp), f), "sum-based X lift")
            check(ly == mul(mul(e, yp), f), "sum-based Y lift")
            check(mul(lx, ly) == mul(mul(e, mul(xp, yp)), f),
                  "centered product identity")
            check(all(abs(v) <= 2*m for a in [lx, ly] for row in a for v in row),
                  "centered entry bound")
            transient = zeros(n)
            put(transient, 0, q, lx)
            put(transient, q, 2*q, ly)
            eta = [F(1, 4), F(1, 100), F(1, 10000)][trial]
            eps = eta/(2*m*n)
            qmat = scale(transient, eps)
            jmat = [[F(1, n) for _ in range(n)] for _ in range(n)]
            p = add(jmat, qmat)
            check(all(sum(row) == 1 for row in p), "row stochasticity")
            check(all(sum(p[i][j] for i in range(n)) == 1 for j in range(n)),
                  "column stochasticity")
            check(all((1-eta)/n <= v <= (1+eta)/n and v > 0
                      for row in p for v in row), "positive near-uniform entries")
            check(power(p, 3) == jmat, "exact three-step mixing")
            check(rank(power(p, 3)) == 1, "persistent rank one")
            pp = eye(n)
            for t in range(1, 7):
                pp = mul(pp, p)
                check(all(pp[i][i] == F(1, n) for i in range(n)),
                      "fixed return diagonals through six powers")
            zmat = inv(add(sub(eye(n), p), jmat))
            polynomial_z = add(add(eye(n), qmat), power(qmat, 2))
            check(zmat == polynomial_z, "exact fundamental polynomial")
            check(all(zmat[i][i] == 1 for i in range(n)), "unit fundamental diagonal")
            h = hitting_from_fundamental(zmat)
            check(h == hitting_by_first_step(p), "independent first-passage solution")
            hcorner = block(h, 0, 2*q, q, q)
            hrec = scale(recover_by_sums(hcorner), -b*b/(n*eps*eps))
            check(hrec == mul(x, y), "first-passage product recovery")
            record("positive_three_step_chains")
            for discount in [F(1, 2), F(2, 3)]:
                response = inv(sub(eye(n), scale(p, discount)))
                poly_response = add(
                    add(eye(n), scale(jmat, discount/(1-discount))),
                    add(scale(qmat, discount), scale(power(qmat, 2), discount**2)))
                check(response == poly_response, "discounted polynomial identity")
                corner = block(response, 0, 2*q, q, q)
                recovered = scale(recover_by_sums(corner),
                                  b*b/(discount*discount*eps*eps))
                check(recovered == mul(x, y), "discounted product recovery")
                check(recover_by_sums(corner) == mul(mul(f, corner), e),
                      "linear-time recovery by sums")
                record("discounted_product_recoveries")
            two_nilpotent = zeros(n)
            put(two_nilpotent, 0, q, scale(lx, eps))
            two = add(jmat, two_nilpotent)
            check(power(two, 2) == jmat, "two-step control mixing")
            control_z = add(eye(n), two_nilpotent)
            check(control_z == inv(add(sub(eye(n), two), jmat)),
                  "two-step linear fundamental")
            control_h = hitting_from_fundamental(control_z)
            check(control_h == hitting_by_first_step(two),
                  "two-step hitting formula")
            for discount in [F(1, 2), F(2, 3)]:
                control_response = add(
                    add(eye(n), scale(jmat, discount/(1-discount))),
                    scale(two_nilpotent, discount))
                check(control_response == inv(sub(eye(n), scale(two, discount))),
                      "two-step linear discounted response")
            record("positive_two_step_control_chains")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    default = Path(__file__).resolve().parents[1]/"verification"/"finite_memory.json"
    parser.add_argument("--output", type=Path, default=default)
    args = parser.parse_args()
    verify_stable_cores()
    verify_triangular_and_nilpotent_gadgets()
    verify_markov()
    report = {
        "status": "PASS",
        "arithmetic": "exact Python fractions; deterministic random seed 20261202",
        "case_counts": COUNTS,
        "total_cases": sum(COUNTS.values()),
        "assertions_passed": ASSERTIONS,
        "scope": "Finite identity checks only. No implementation or empirical "
                 "verification of the imported fast asymptotic algorithms.",
        "coverage": [
            "Conjugated persistent/nilpotent splittings with rank 0, 1, intermediate, and full.",
            "Repeated eigenvalues and nontrivial persistent Jordan blocks.",
            "Drazin identities and rational Taylor classification.",
            "Rectangular and nilpotent matrix-product recovery.",
            "Strict positivity, exact finite mixing, and fixed return diagonals.",
            "All-pairs first passage checked against independent linear systems.",
            "Near-uniform parameters 1/4, 1/100, and 1/10000.",
        ],
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
