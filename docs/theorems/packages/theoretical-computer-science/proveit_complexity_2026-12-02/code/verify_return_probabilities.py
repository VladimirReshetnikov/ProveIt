#!/usr/bin/env python3
"""Exact finite checks for the Cayley return-probability complexity theorem.

Only Python's standard library is required. All arithmetic is rational.
This reference implementation uses direct transforms and naive multiplication;
it does not implement the imported asymptotically fast matrix algorithm, and
finite tests do not prove the asymptotic lower bound.
"""
from fractions import Fraction as F
import argparse
import json
import math
from pathlib import Path
import random


def group(d):
    D = 1 << d
    return [(x, y, z) for x in range(D) for y in range(D) for z in range(2)]


def dot(x, y):
    return (x & y).bit_count() & 1


def mul(g, h):
    x, y, z = g
    a, b, c = h
    return (x ^ a, y ^ b, z ^ c ^ dot(y, a))


def inverse(g):
    x, y, z = g
    return (x, y, z ^ dot(x, y))


def representation_action(g, b):
    """Return (basis index, sign) for rho(g)e_b."""
    x, y, z = g
    return (b ^ x, (-1) ** (z ^ dot(y, b)))


def zero_matrix(n):
    return [[F(0) for _ in range(n)] for _ in range(n)]


def identity_matrix(n):
    A = zero_matrix(n)
    for i in range(n):
        A[i][i] = F(1)
    return A


def matrix_multiply(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), F(0))
             for j in range(len(B[0]))] for i in range(len(A))]


def trace(A):
    return sum((A[i][i] for i in range(len(A))), F(0))


def convolution(p, q, G):
    result = {g: F(0) for g in G}
    for g in G:
        for h in G:
            result[mul(g, h)] += p[g] * q[h]
    return result


def fourier(p, d):
    """Return the D^2 scalar character coefficients and one D-by-D block."""
    D = 1 << d
    G = group(d)
    a = {(u, v): sum((p[x, y, z] * (-1)**(dot(u, x) ^ dot(v, y))
                      for x, y, z in G), F(0))
         for u in range(D) for v in range(D)}
    B = zero_matrix(D)
    for x in range(D):
        for b in range(D):
            B[b ^ x][b] = sum((p[x, y, z] * (-1)**(z ^ dot(y, b))
                                for y in range(D) for z in range(2)), F(0))
    return a, B


def inverse_fourier(a, B, d):
    D = 1 << d
    p = {}
    for x in range(D):
        for y in range(D):
            s = sum((a[u, v] * (-1)**(dot(u, x) ^ dot(v, y))
                     for u in range(D) for v in range(D)), F(0))/(D*D)
            q = sum((B[b ^ x][b] * (-1)**dot(b, y)
                     for b in range(D)), F(0))/D
            for z in range(2):
                p[x, y, z] = (s + (-1)**z*q)/2
    return p


def returns_direct(p, d):
    G = group(d)
    pp = convolution(p, p, G)
    return (p[0, 0, 0], pp[0, 0, 0],
            sum((pp[g]*p[inverse(g)] for g in G), F(0)))


def returns_fourier(a, B, d):
    D = 1 << d
    N = 2*D*D
    powers = []
    current = identity_matrix(D)
    for k in range(1, 4):
        current = matrix_multiply(current, B)
        powers.append((sum((v**k for v in a.values()), F(0))
                       + D*trace(current))/N)
    return tuple(powers)


def symmetric_three_block(X, Y, Z, D):
    m = len(X)
    assert 3*m <= D
    S = zero_matrix(D)
    for i in range(m):
        for j in range(m):
            S[i][m+j] = S[m+j][i] = X[i][j]
            S[m+i][2*m+j] = S[2*m+j][m+i] = Y[i][j]
            S[2*m+i][j] = S[j][2*m+i] = Z[i][j]
    return S


def fixed_second_moment_matrix(X, Y, Z, D):
    """Rational stereographic normalization with two cancelling diagonals."""
    m = len(X)
    assert 3*m+2 <= D
    S = symmetric_three_block(X, Y, Z, D)
    Q = sum((v*v for A in (X, Y, Z) for row in A for v in row), F(0))
    M = [[2*v/(1+Q) for v in row] for row in S]
    t = (1-Q)/(1+Q)
    M[3*m][3*m] = t
    M[3*m+1][3*m+1] = -t
    return M, Q


def random_reversible_law(d, rng):
    """A positive reversible law within relative 1/4 of the uniform law."""
    G = group(d)
    weights = {}
    for g in G:
        if g not in weights:
            weights[g] = weights[inverse(g)] = rng.randrange(20, 26)
    total = sum(weights.values())
    return {g: F(weights[g], total) for g in G}


def check_group_and_general_laws():
    records = []
    rng = random.Random(20261202)
    for d in range(1, 4):
        D = 1 << d
        G = group(d)
        N = len(G)
        e = (0, 0, 0)
        assert all(mul(g, inverse(g)) == e == mul(inverse(g), g) for g in G)
        triples = [(g, h, k) for g in G for h in G for k in G] if d == 1 else [
            (rng.choice(G), rng.choice(G), rng.choice(G)) for _ in range(100)]
        assert all(mul(mul(g, h), k) == mul(g, mul(h, k)) for g, h, k in triples)
        for _ in range(100):
            g, h = rng.choice(G), rng.choice(G)
            for b in range(D):
                j, s = representation_action(h, b)
                k, t = representation_action(g, j)
                expected_k, expected_sign = representation_action(mul(g, h), b)
                assert (k, s*t) == (expected_k, expected_sign)
        p = random_reversible_law(d, rng)
        assert sum(p.values(), F(0)) == 1
        assert all(p[g] == p[inverse(g)] and p[g] > 0 for g in G)
        assert all(abs(p[g]-F(1,N)) <= F(1,4*N) for g in G)
        a, B = fourier(p, d)
        assert inverse_fourier(a, B, d) == p
        assert all(B[i][j] == B[j][i] for i in range(D) for j in range(D))
        direct = returns_direct(p, d)
        transformed = returns_fourier(a, B, d)
        assert direct == transformed
        records.append({"d":d,"D":D,"N":N,
                        "return_probabilities":[str(v) for v in direct],
                        "group_checks":"passed","fourier_roundtrip":"passed",
                        "return_identity":"passed"})
    return records


def check_fixed_first_two(seed, d=3, delta_multiplier=F(1,2)):
    rng = random.Random(seed)
    D = 1 << d
    N = 2*D*D
    m = (D-2)//3
    X, Y, Z = [[[F(rng.randrange(-3,4),3) for _ in range(m)]
                  for _ in range(m)] for _ in range(3)]
    M, Q = fixed_second_moment_matrix(X, Y, Z, D)
    T = trace(matrix_multiply(matrix_multiply(X, Y), Z))
    assert trace(M) == 0
    assert trace(matrix_multiply(M, M)) == 2
    assert trace(matrix_multiply(matrix_multiply(M, M), M)) == 48*T/(1+Q)**3
    assert all(abs(v) <= 1 for row in M for v in row)
    epsilon = F(1,4)
    delta = epsilon*delta_multiplier/N
    B = [[delta*v for v in row] for row in M]
    a = {(u,v): F(int(u == 0 and v == 0))
         for u in range(D) for v in range(D)}
    p = inverse_fourier(a, B, d)
    G = group(d)
    assert all(p[g] > 0 and p[g] == p[inverse(g)] for g in G)
    assert sum(p.values(), F(0)) == 1
    assert all(abs(p[g]-F(1,N)) <= epsilon/(2*N) for g in G)
    assert all(p[x,y,0]+p[x,y,1] == F(1,D*D)
               for x in range(D) for y in range(D))
    assert fourier(p, d) == (a, B)
    r1, r2, r3 = returns_direct(p, d)
    assert (r1, r2, r3) == returns_fourier(a, B, d)
    assert r1 == F(1,N)
    assert r2 == F(1,N) + F(2*D,N)*delta**2
    assert r3 == F(1,N) + F(48*D,N)*delta**3*T/(1+Q)**3
    recovered = (r3-F(1,N))*F(N,48*D)*(1+Q)**3/delta**3
    assert recovered == T
    return {"seed":seed,"D":D,"N":N,"matrix_side":m,
            "delta":str(delta),
            "trXYZ":str(T),"fixed_r1":str(r1),"fixed_r2":str(r2),
            "r3":str(r3),"all_checks":"passed"}


def shifted_triangle(X, Y, Z, a, b, c, v, D):
    """S=(triangle(aX,bY,cZ)+v I_(3m)) direct_sum [-3mv]."""
    m = len(X)
    assert 3*m+3 <= D
    scaled = [[[coefficient*x for x in row] for row in A]
              for coefficient, A in ((a,X),(b,Y),(c,Z))]
    S = symmetric_three_block(*scaled, D)
    for i in range(3*m):
        S[i][i] = v
    S[3*m][3*m] = -3*m*v
    return S


def sphere_normalize(S, slack_start):
    """Normalize any traceless symmetric S, adding two unused diagonal slots."""
    Q = trace(matrix_multiply(S, S))/2
    M = [[2*x/(1+Q) for x in row] for row in S]
    tau = (1-Q)/(1+Q)
    M[slack_start][slack_start] = tau
    M[slack_start+1][slack_start+1] = -tau
    return M, Q


def check_all_fixed_steps(seed, delta_multiplier=F(1,2), d=3):
    """Direct group convolutions through step six for the shifted sphere."""
    rng = random.Random(1000+seed)
    D = 1 << d
    N = 2*D*D
    m = (D-3)//3
    X, Y, Z = [[[F(rng.randrange(-4,5),5) for _ in range(m)]
                for _ in range(m)] for _ in range(3)]
    a,b,c,v = F(1,3),F(-2,5),F(3,4),F(-1,7)
    S = shifted_triangle(X,Y,Z,a,b,c,v,D)
    M, Q = sphere_normalize(S,3*m+1)
    assert trace(S) == 0
    assert trace(M) == 0
    assert trace(matrix_multiply(M,M)) == 2
    # Diagonals of S are now nonzero, so the general bound is sqrt(2),
    # verified without irrational arithmetic as entry^2 <= 2.
    assert all(x*x <= 2 for row in M for x in row)
    epsilon = F(1,4)
    delta = epsilon*delta_multiplier/N
    coefficients = {(u,w):F(int(u == 0 and w == 0))
                    for u in range(D) for w in range(D)}
    B = [[delta*x for x in row] for row in M]
    p = inverse_fourier(coefficients,B,d)
    G = group(d)
    assert all(p[g] > 0 and p[g] == p[inverse(g)] for g in G)
    assert sum(p.values(),F(0)) == 1
    assert all(abs(p[g]-F(1,N)) <= epsilon/(2*N) for g in G)
    assert p[0,0,0] == F(1,N)
    assert fourier(p,d) == (coefficients,B)
    law = {g:F(int(g == (0,0,0))) for g in G}
    S_power = identity_matrix(D)
    B_power = identity_matrix(D)
    records = []
    for step in range(1,7):
        law = convolution(law,p,G)
        S_power = matrix_multiply(S_power,S)
        B_power = matrix_multiply(B_power,B)
        r = law[0,0,0]
        assert r == (1+D*trace(B_power))/N
        if step == 2:
            assert r == F(1,N)+F(2*D,N)*delta**2
        if step >= 3:
            cleared = ((1+Q)**step*F(N,D)/delta**step*(r-F(1,N))
                       -(1+(-1)**step)*(1-Q)**step)/(2**step)
            assert cleared == trace(S_power)
            records.append({"step":step,"return_probability":str(r),
                            "cleared_trace":str(cleared),"identity":"passed"})
    return {"seed":seed,"D":D,"N":N,"matrix_side":m,
            "delta":str(delta),"normalization":"passed",
            "direct_convolution_checks":records}


def poly_add(p, q):
    out = dict(p)
    for powers, coefficient in q.items():
        out[powers] = out.get(powers,F(0))+coefficient
        if not out[powers]:
            del out[powers]
    return out


def poly_multiply(p, q, caps=(1,1,1,3)):
    """Multiply in Q[a,b,c,v]/(a^2,b^2,c^2,v^4).

    The discarded terms cannot contribute to any target coefficient
    a*b*c*v^(step-3) for steps 3 through 6.
    """
    out = {}
    for powers1, coefficient1 in p.items():
        for powers2, coefficient2 in q.items():
            powers = tuple(x+y for x,y in zip(powers1,powers2))
            if any(x>cap for x,cap in zip(powers,caps)):
                continue
            out[powers] = out.get(powers,F(0))+coefficient1*coefficient2
            if not out[powers]:
                del out[powers]
    return out


def poly_matrix_multiply(A,B):
    n = len(A)
    out = [[{} for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            for k in range(n):
                out[i][j] = poly_add(out[i][j],poly_multiply(A[i][k],B[k][j]))
    return out


def check_coefficient_identity(seed, m=2):
    """Exact polynomial-algebra verification with noncommuting 2-by-2 inputs."""
    rng = random.Random(2000+seed)
    X,Y,Z = [[[F(rng.randrange(-3,4),3) for _ in range(m)]
              for _ in range(m)] for _ in range(3)]
    n = 3*m+1
    P = [[{} for _ in range(n)] for _ in range(n)]
    powers_a,powers_b,powers_c,powers_v = (1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)
    for i in range(m):
        for j in range(m):
            P[i][m+j] = P[m+j][i] = {powers_a:X[i][j]}
            P[m+i][2*m+j] = P[2*m+j][m+i] = {powers_b:Y[i][j]}
            P[2*m+i][j] = P[j][2*m+i] = {powers_c:Z[i][j]}
    for i in range(3*m):
        P[i][i] = {powers_v:F(1)}
    P[3*m][3*m] = {powers_v:F(-3*m)}
    current = [[{(0,0,0,0):F(1)} if i == j else {}
                for j in range(n)] for i in range(n)]
    T = trace(matrix_multiply(matrix_multiply(X,Y),Z))
    records = []
    for step in range(1,7):
        current = poly_matrix_multiply(current,P)
        if step >= 3:
            coefficient = sum((current[i][i].get((1,1,1,step-3),F(0))
                               for i in range(n)),F(0))
            expected = 6*math.comb(step,3)*T
            assert coefficient == expected
            records.append({"step":step,"coefficient":str(coefficient),
                            "expected":str(expected),"identity":"passed"})
    return {"seed":seed,"matrix_side":m,"trXYZ":str(T),
            "ring":"Q[a,b,c,v]/(a^2,b^2,c^2,v^4)","checks":records}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write the same JSON result to this path")
    parser.add_argument("--delta-multiplier", default="1/2",
                        help="rational c in (0,1/2], using delta=epsilon*c/N")
    args = parser.parse_args()
    delta_multiplier = F(args.delta_multiplier)
    if not 0 < delta_multiplier <= F(1,2):
        parser.error("--delta-multiplier must belong to (0,1/2]")
    general = check_group_and_general_laws()
    fixed = [check_fixed_first_two(seed,delta_multiplier=delta_multiplier) for seed in range(6)]
    assert len({item["fixed_r1"] for item in fixed}) == 1
    assert len({item["fixed_r2"] for item in fixed}) == 1
    assert len({item["r3"] for item in fixed}) > 1
    result = {"arithmetic":"fractions.Fraction (exact rational)",
              "scope":"Finite identities only; no asymptotic or novelty verification.",
              "delta_convention":"delta=epsilon*multiplier/N, epsilon=1/4",
              "delta_multiplier":str(delta_multiplier),
              "general_law_tests":general,"fixed_first_two_tests":fixed,
              "all_fixed_steps_tests":[check_all_fixed_steps(seed,delta_multiplier)
                                       for seed in range(2)],
              "coefficient_tests":[check_coefficient_identity(seed) for seed in range(3)],
              "all_passed":True}
    data = json.dumps(result, indent=2)+"\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(data, encoding="utf-8")
    print(data, end="")


if __name__ == "__main__":
    main()
