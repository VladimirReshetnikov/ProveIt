#!/usr/bin/env python3
"""Exact finite-field verification of the explicit twisted-XOR normal form.

Checks identities underlying the proof, NOT the imported asymptotic circuit
bounds. Uses F_5, where i=2 is a square root of -1. No external dependencies.
"""
import argparse
import json
import random

P = 5
I = 2


def parity(x):
    return x.bit_count() & 1


def bilinear(x, rows, y):
    value = 0
    while x:
        bit = x & -x
        value ^= parity(rows[bit.bit_length() - 1] & y)
        x ^= bit
    return value


def transpose(rows):
    n = len(rows)
    return [sum(((rows[j] >> i) & 1) << j for j in range(n))
            for i in range(n)]


def symplectic_basis(rows):
    n = len(rows)
    kt = transpose(rows)
    k = [rows[j] ^ kt[j] for j in range(n)]
    rem = [1 << j for j in range(n)]
    pairs = []
    while True:
        found = next(((a, b) for a in range(len(rem))
                      for b in range(a + 1, len(rem))
                      if bilinear(rem[a], k, rem[b])), None)
        if found is None:
            break
        a, b = found
        u, v = rem[a], rem[b]
        rest = [w for j, w in enumerate(rem) if j not in (a, b)]
        rem = [w ^ (u if bilinear(w, k, v) else 0)
                 ^ (v if bilinear(w, k, u) else 0) for w in rest]
        pairs.append((u, v))
    basis = [v for uv in pairs for v in uv] + rem
    r = len(pairs)
    for a in range(n):
        for b in range(n):
            expected = int(a < 2*r and b == (a ^ 1))
            assert bilinear(basis[a], k, basis[b]) == expected
    return basis, r


def monomial_map(rows, basis):
    n = len(rows)
    mapped, phases = [], []
    for mask in range(1 << n):
        old = 0
        phase = 1
        for j, v in enumerate(basis):
            if (mask >> j) & 1:
                # g_v = i^(v^T B v) e_v, so g_v^2=1.
                if bilinear(v, rows, v):
                    phase = phase * I % P
                if bilinear(old, rows, v):
                    phase = -phase % P
                old ^= v
        mapped.append(old)
        phases.append(phase)
    assert len(set(mapped)) == 1 << n
    return mapped, phases


def unpack(mask, r):
    alpha = sum(((mask >> (2*j)) & 1) << j for j in range(r))
    beta = sum(((mask >> (2*j + 1)) & 1) << j for j in range(r))
    return alpha, beta, mask >> (2*r)


def pack(alpha, beta, gamma, r):
    mask = gamma << (2*r)
    for j in range(r):
        mask |= ((alpha >> j) & 1) << (2*j)
        mask |= ((beta >> j) & 1) << (2*j + 1)
    return mask


def fwht(values):
    result = values[:]
    stride = 1
    while stride < len(result):
        for start in range(0, len(result), 2*stride):
            for j in range(stride):
                a, b = result[start+j], result[start+j+stride]
                result[start+j] = (a + b) % P
                result[start+j+stride] = (a - b) % P
        stride *= 2
    return result


def to_blocks(original, mapped, phases, r):
    n = len(original).bit_length() - 1
    d, q = 1 << r, 1 << (n - 2*r)
    canonical = [original[mapped[j]] * pow(phases[j], -1, P) % P
                 for j in range(1 << n)]
    central = [[[0] * d for _ in range(d)] for _ in range(q)]
    for alpha in range(d):
        for beta in range(d):
            transformed = fwht([canonical[pack(alpha, beta, g, r)]
                                for g in range(q)])
            for sigma in range(q):
                central[sigma][alpha][beta] = transformed[sigma]
    blocks = [[[0] * d for _ in range(d)] for _ in range(q)]
    for sigma in range(q):
        for beta in range(d):
            transformed = fwht([central[sigma][alpha][beta]
                                for alpha in range(d)])
            for s in range(d):
                blocks[sigma][s][s ^ beta] = transformed[s]
    return blocks


def from_blocks(blocks, mapped, phases, r):
    q, d = len(blocks), len(blocks[0])
    central = [[[0] * d for _ in range(d)] for _ in range(q)]
    inv_d, inv_q = pow(d, -1, P), pow(q, -1, P)
    for sigma in range(q):
        for beta in range(d):
            values = fwht([blocks[sigma][s][s ^ beta] for s in range(d)])
            for alpha in range(d):
                central[sigma][alpha][beta] = values[alpha] * inv_d % P
    canonical = [0] * (q*d*d)
    for alpha in range(d):
        for beta in range(d):
            values = fwht([central[sigma][alpha][beta] for sigma in range(q)])
            for gamma in range(q):
                canonical[pack(alpha, beta, gamma, r)] = values[gamma] * inv_q % P
    original = [0] * len(mapped)
    for j, old in enumerate(mapped):
        original[old] = phases[j] * canonical[j] % P
    return original


def direct_product(f, g, rows):
    result = [0] * len(f)
    for x, a in enumerate(f):
        for y, b in enumerate(g):
            sign = -1 if bilinear(x, rows, y) else 1
            result[x ^ y] = (result[x ^ y] + sign*a*b) % P
    return result


def matrix_product(a, b):
    d = len(a)
    return [[sum(a[i][k] * b[k][j] for k in range(d)) % P
             for j in range(d)] for i in range(d)]


def verify_one(rows, rng):
    n = len(rows)
    basis, r = symplectic_basis(rows)
    mapped, phases = monomial_map(rows, basis)
    N = 1 << n
    # Check every basis product; this simultaneously checks all structure constants.
    for x in range(N):
        ax, bx, _ = unpack(x, r)
        for y in range(N):
            ay, by, _ = unpack(y, r)
            lhs = phases[x] * phases[y]
            if bilinear(mapped[x], rows, mapped[y]):
                lhs = -lhs
            rhs = phases[x ^ y] * (-1 if parity(bx & ay) else 1)
            assert lhs % P == rhs % P
    f, g = [[rng.randrange(P) for _ in range(N)] for _ in range(2)]
    af, ag = [to_blocks(v, mapped, phases, r) for v in (f, g)]
    assert from_blocks(af, mapped, phases, r) == f
    product_blocks = [matrix_product(a, b) for a, b in zip(af, ag)]
    got = from_blocks(product_blocks, mapped, phases, r)
    expected = direct_product(f, g, rows)
    assert got == expected
    # Central specialization is tensor([[1,2],[2,1]],t) independently in each pair coordinate.
    t = n - 2*r
    canonical_b = [0] * N
    for gamma in range(1 << t):
        canonical_b[pack(0, 0, gamma, r)] = pow(2, gamma.bit_count(), P)
    old_b = [0] * N
    for j, old in enumerate(mapped):
        old_b[old] = phases[j] * canonical_b[j] % P
    central_actual = direct_product(f, old_b, rows)
    canonical_f = [f[mapped[j]] * pow(phases[j], -1, P) % P for j in range(N)]
    for alpha in range(1 << r):
        for beta in range(1 << r):
            for z in range(1 << t):
                wanted = sum(canonical_f[pack(alpha, beta, x, r)] *
                             pow(2, (x ^ z).bit_count(), P)
                             for x in range(1 << t)) % P
                j = pack(alpha, beta, z, r)
                assert central_actual[mapped[j]] == phases[j] * wanted % P
    # Identity coefficient of (f*g)*h is the signed diagonal pairing.
    h = [rng.randrange(P) for _ in range(N)]
    scalar = direct_product(expected, h, rows)[0]
    formula = sum((-1 if bilinear(z, rows, z) else 1)*expected[z]*h[z]
                  for z in range(N)) % P
    assert scalar == formula
    return {"n": n, "r": r, "N": N, "block_count": 1 << t,
            "matrix_side": 1 << r, "basis_products_checked": N*N}


def graph_rows(n, edges):
    # Use the upper-triangular orientation; B+B^T is the graph adjacency matrix.
    rows = [0] * n
    for a, b in edges:
        a, b = min(a, b), max(a, b)
        rows[a] |= 1 << b
    return rows


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=6)
    parser.add_argument("--trials", type=int, default=10)
    parser.add_argument("--seed", type=int, default=20261202)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    checks = []
    for n in range(args.max_n + 1):
        cases = [[0]*n]
        cases.append(graph_rows(n, [(j, j+1) for j in range(0, n-1, 2)]))
        cases.append(graph_rows(n, [(a,b) for a in range(n//2) for b in range(n//2,n)]))
        cases += [[rng.randrange(1 << n) for _ in range(n)] for _ in range(args.trials)]
        for rows in cases:
            checks.append(verify_one(rows, rng))
    result = {"status": "PASS", "field": "F_5", "seed": args.seed,
              "cases": len(checks),
              "basis_products_checked": sum(c["basis_products_checked"] for c in checks),
              "max_n": args.max_n,
              "checks": ["symplectic form", "monomial basis multiplication",
                         "Walsh coordinate maps", "all convolution coefficients",
                         "central Fourier specialization", "scalar identity pairing"],
              "warning": "Finite exact checks verify construction identities, not imported complexity theorems.",
              "rank_parameters_observed": sorted(set((c["n"], c["r"]) for c in checks))}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
