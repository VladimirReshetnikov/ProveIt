#!/usr/bin/env python3
"""Exact-arithmetic checks for the cancellation–rank note.

This checks finite sharpness constructions and examples of the diagonal-tail
lemma. It is supporting evidence, not a substitute for the mathematical proof.
Uses only Python's standard library. No approximate rank computations.
"""

from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import random


def zeros(n):
    return [[Q(0) for _ in range(n)] for _ in range(n)]


def rank(matrix):
    a = [row[:] for row in matrix]
    m, n = len(a), len(a[0])
    r = 0
    for j in range(n):
        pivot = next((i for i in range(r, m) if a[i][j]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        v = a[r][j]
        a[r] = [x / v for x in a[r]]
        for i in range(r + 1, m):
            v = a[i][j]
            if v:
                a[i] = [x - v * y for x, y in zip(a[i], a[r])]
        r += 1
        if r == m:
            break
    return r


def pt(matrix, p, q):
    return [[matrix[(a // q) * q + b % q][(b // q) * q + a % q]
             for b in range(p * q)] for a in range(p * q)]


def pt_multi(matrix, dims, cut):
    labels = list(product(*(range(d) for d in dims)))
    index = {label: k for k, label in enumerate(labels)}
    answer = zeros(len(labels))
    for a, x in enumerate(labels):
        for b, y in enumerate(labels):
            row = tuple(y[i] if i in cut else x[i] for i in range(len(dims)))
            col = tuple(x[i] if i in cut else y[i] for i in range(len(dims)))
            answer[a][b] = matrix[index[row]][index[col]]
    return answer


def negative_mass(matrix):
    return sum((-x for row in matrix for x in row if x < 0), Q(0))


def block_example(d, k, ell):
    """k noisy positive blocks, ell exact signed blocks, then singletons."""
    assert d % 2 == 0
    D = d * d
    assert k + ell <= D // 4
    A, B = zeros(D), zeros(D)
    swap = [[1, 0, 0, 0], [0, 0, 1, 0],
            [0, 1, 0, 0], [0, 0, 0, 1]]
    omega = [1, 0, 0, 1]
    blocks = [[(i + a) * d + (j + b) for a in range(2) for b in range(2)]
              for i in range(0, d, 2) for j in range(0, d, 2)]
    for number, labels in enumerate(blocks):
        if number < k:
            for a in range(2):
                for b in range(2):
                    A[labels[a]][labels[b]] = Q(1, D)
        elif number < k + ell:
            for a in range(4):
                for b in range(4):
                    A[labels[a]][labels[b]] = Q(int(a == b) - swap[a][b], D)
                    B[labels[a]][labels[b]] = Q(omega[a] * omega[b], D)
        else:
            for label in labels:
                A[label][label] = Q(1, D)
    BG = pt(B, d, d)
    F = [[x + y for x, y in zip(a, b)] for a, b in zip(A, BG)]
    assert all(x >= 0 for row in F for x in row)
    assert sum(map(sum, F), Q(0)) == 1
    eta = negative_mass(A) + negative_mass(B)
    delta = sum((abs(F[a][b] - Q(int(a == b), D))
                 for a in range(D) for b in range(D)), Q(0)) / 2
    R = rank(A) + rank(B)
    assert R == D - 3 * k - 2 * ell
    assert eta == Q(2 * ell, D)
    assert delta == Q(2 * k, D)
    assert Q(R, D) + eta + Q(3, 2) * delta == 1
    assert R * (1 + 2 * eta) >= D * (1 - delta) ** 2
    return {"d": d, "positive_blocks": k, "signed_blocks": ell,
            "rank_budget": R, "negative_mass": str(eta), "tv_error": str(delta)}


def check_tail(M):
    n = len(M)
    r = rank(M)
    positive_diagonal = sorted((max(M[j][j], Q(0)) for j in range(n)), reverse=True)
    tail = sum(positive_diagonal[r:], Q(0))
    diagonal_negative = sum((max(-M[j][j], Q(0)) for j in range(n)), Q(0))
    off = sum((abs(M[i][j]) for i in range(n) for j in range(n) if i != j), Q(0))
    assert tail <= diagonal_negative + off / 2


def main():
    examples = []
    for d in (2, 4, 6):
        for k in range(d * d // 4 + 1):
            for ell in range(d * d // 4 - k + 1):
                examples.append(block_example(d, k, ell))
    rng = random.Random(20261130)
    checked = 0
    for n in range(1, 10):
        for nominal_rank in range(n + 1):
            for _ in range(8):
                U = [[Q(rng.randrange(-4, 5)) for _ in range(nominal_rank)] for _ in range(n)]
                V = [[Q(rng.randrange(-4, 5)) for _ in range(n)] for _ in range(nominal_rank)]
                M = [[sum((U[i][t] * V[t][j] for t in range(nominal_rank)), Q(0))
                      for j in range(n)] for i in range(n)]
                check_tail(M)
                checked += 1
    cut_checks = 0
    probability_checks = 0
    dims = (2, 2, 2)
    D = 8
    cuts = [frozenset(i for i in range(3) if mask >> i & 1) for mask in range(8)]
    for _ in range(30):
        M = [[Q(rng.randrange(-4, 5)) for _ in range(D)] for _ in range(D)]
        for cut in cuts:
            MG = pt_multi(M, dims, cut)
            assert pt_multi(MG, dims, cut) == M
            assert [MG[j][j] for j in range(D)] == [M[j][j] for j in range(D)]
            assert negative_mass(MG) == negative_mass(M)
            assert sum((abs(x) for row in MG for x in row), Q(0)) == sum((abs(x) for row in M for x in row), Q(0))
            cut_checks += 1
        for number_pieces in (1, 2, 3, 4):
            pieces = []
            for i in range(number_pieces):
                u = [Q(rng.randrange(1, 5)) for _ in range(D)]
                v = [Q(rng.randrange(1, 5)) for _ in range(D)]
                pieces.append(pt_multi([[x * y for y in v] for x in u], dims, cuts[i]))
            F = [[sum((M[a][b] for M in pieces), Q(0)) for b in range(D)] for a in range(D)]
            mass = sum(map(sum, F), Q(0))
            F = [[x / mass for x in row] for row in F]
            delta = sum((abs(F[a][b] - Q(int(a == b), D)) for a in range(D) for b in range(D)), Q(0)) / 2
            R = number_pieces
            assert Q(R, D) + Q(3, 2) * delta >= 1
            assert R >= D * (1 - delta) ** 2
            probability_checks += 1
    result = {"status": "all exact-arithmetic checks passed",
              "sharpness_examples_checked": len(examples),
              "diagonal_tail_examples_checked": checked,
              "multipartite_cut_checks": cut_checks,
              "multipartite_probability_checks": probability_checks,
              "examples": examples,
              "scope": "Finite checks support, but do not replace, the general proof."}
    path = Path(__file__).with_name("cancellation_checks.json")
    path.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "examples"}, indent=2))


if __name__ == "__main__":
    main()
