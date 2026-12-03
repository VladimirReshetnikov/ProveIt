#!/usr/bin/env python3
"""Exact small-instance checks for the degree-weighted forest reduction.

This is a reference verifier, not the imported subexponential algorithm.
It deliberately uses exhaustive enumeration to check independent identities.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial
import json
import random
from pathlib import Path


def compositions(total, slots):
    if slots == 0:
        if total == 0:
            yield ()
        return
    if slots == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, slots - 1):
            yield (first,) + rest


def pmul(a, b, cap):
    out = {}
    for alpha, av in a.items():
        for beta, bv in b.items():
            gamma = tuple(x + y for x, y in zip(alpha, beta))
            if sum(gamma) <= cap:
                out[gamma] = out.get(gamma, F(0)) + av * bv
    return {key: val for key, val in out.items() if val}


def linear(v):
    r = len(v)
    out = {}
    for j, a in enumerate(v):
        if a:
            e = tuple(int(j == k) for k in range(r))
            out[e] = F(a)
    return out


def arrival_poly(v, root, base, w, cap):
    """Sum_k w(root,base+k) (v.y)^k/k!, in its monomial basis."""
    r = len(v)
    out = {}
    for k in range(cap + 1):
        if base + k >= len(w[root]):
            continue
        weight = w[root][base + k]
        if not weight:
            continue
        for alpha in compositions(k, r):
            value = F(weight)
            for a, exp in zip(v, alpha):
                value *= F(a) ** exp / factorial(exp)
            if value:
                out[alpha] = value
    return out


def dense_completion(tails, base, roots, U, V, weights):
    n, r, t = len(base), len(U[0]), len(tails)
    zpoly = {tuple(0 for _ in range(r)): F(1)}
    for i in tails:
        zpoly = pmul(zpoly, linear(U[i]), t)
    ypoly = {tuple(0 for _ in range(r)): F(1)}
    for i in range(n):
        ypoly = pmul(ypoly, arrival_poly(V[i], roots[i], base[i], weights[i], t), t)
    answer = F(0)
    for alpha, value in zpoly.items():
        fac = 1
        for a in alpha:
            fac *= factorial(a)
        answer += value * ypoly.get(alpha, F(0)) * fac
    return answer


def dense_bruteforce(tails, base, roots, D, weights):
    n = len(base)
    answer = F(0)
    for heads in product(range(n), repeat=len(tails)):
        ds = list(base)
        value = F(1)
        for i, j in zip(tails, heads):
            ds[j] += 1
            value *= D[i][j]
        for i in range(n):
            if ds[i] >= len(weights[i][roots[i]]):
                value = 0
                break
            value *= weights[i][roots[i]][ds[i]]
        answer += value
    return answer


def minor_det(D, I, J):
    k = len(I)
    answer = F(0)
    for pi in permutations(range(k)):
        inv = sum(pi[a] > pi[b] for a in range(k) for b in range(a + 1, k))
        value = F((-1) ** inv)
        for a in range(k):
            value *= D[I[a]][J[pi[a]]]
        answer += value
    return answer


def cycle_count(pi, vertices):
    unseen = set(vertices)
    count = 0
    while unseen:
        start = next(iter(unseen))
        cur = start
        while cur in unseen:
            unseen.remove(cur)
            cur = pi[cur]
        count += 1
    return count


def forest_direct(A, weights):
    n = len(A)
    choices = [[-1] + [j for j in range(n) if i != j and A[i][j]] for i in range(n)]
    answer = F(0)
    for to in product(*choices):
        cyclic = False
        for i in range(n):
            seen = set()
            j = i
            while j != -1:
                if j in seen:
                    cyclic = True
                    break
                seen.add(j)
                j = to[j]
            if cyclic:
                break
        if cyclic:
            continue
        degree = [0] * n
        val = F(1)
        for i, j in enumerate(to):
            if j >= 0:
                degree[j] += 1
                val *= A[i][j]
        for i in range(n):
            val *= weights[i][int(to[i] == -1)][degree[i]]
        answer += val
    return answer


def forest_rank_cycle_formula(S, U, V, weights):
    n, r = len(S), len(U[0])
    D = [[sum(F(U[i][a]) * V[j][a] for a in range(r)) for j in range(n)] for i in range(n)]
    answer = F(0)
    configs = 0
    for k in range(min(n, r) + 1):
        for I in combinations(range(n), k):
            for J in combinations(range(n), k):
                determinant = minor_det(D, I, J)
                if not determinant:
                    continue
                rows = [i for i in range(n) if i not in I]
                cols = [j for j in range(n) if j not in J]
                for permcols in permutations(cols):
                    pi = dict(zip(I, J))
                    pi.update(zip(rows, permcols))
                    blue = set(I) | {i for i in range(n) if pi[i] != i}
                    blue_weight = determinant * (-1) ** cycle_count(pi, blue)
                    for i in blue:
                        if i not in I:
                            blue_weight *= S[i][pi[i]]
                    if not blue_weight:
                        continue
                    red = [i for i in range(n) if i not in blue]
                    # -1 means a root; -2 means an as yet unrouted dense arc.
                    choices = [[-1, -2] + [j for j in range(n) if i != j and S[i][j]] for i in red]
                    for selected in product(*choices):
                        base = [int(i in blue) for i in range(n)]
                        roots = [0] * n
                        tails = []
                        val = blue_weight
                        for i, j in zip(red, selected):
                            if j == -1:
                                roots[i] = 1
                            elif j == -2:
                                tails.append(i)
                            else:
                                base[j] += 1
                                val *= S[i][j]
                        answer += val * dense_completion(tails, base, roots, U, V, weights)
                        configs += 1
    return answer, configs


def solve_linear(matrix, vector):
    n = len(vector)
    a = [[F(x) for x in row] + [F(b)] for row, b in zip(matrix, vector)]
    for j in range(n):
        pivot = next(i for i in range(j, n) if a[i][j])
        a[j], a[pivot] = a[pivot], a[j]
        val = a[j][j]
        a[j] = [x / val for x in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                val = a[i][j]
                a[i] = [x - val * y for x, y in zip(a[i], a[j])]
    return [row[-1] for row in a]


def degree_separation_checks(rng):
    cases = 0
    for d in range(13):
        nodes = list(range(1, d + 2))
        vals = [F(rng.randrange(-8, 9), rng.randrange(1, 5)) for _ in range(d + 1)]
        c = solve_linear([[F(t) ** j for t in nodes] for j in range(d + 1)], vals)
        for j in range(d + 1):
            assert sum(c[a] * nodes[a] ** j for a in range(d + 1)) == vals[j]
            # All subsets of a small star, including distinct incident weights.
        edge_weights = [F(rng.randrange(-4, 5), rng.randrange(1, 4)) for _ in range(d)]
        lhs = F(0)
        for bits in product([0, 1], repeat=d):
            weight = F(1)
            for b, w in zip(bits, edge_weights):
                if b:
                    weight *= w
            lhs += vals[sum(bits)] * weight
        rhs = sum(c[a] * prod_fraction(1 + nodes[a] * w for w in edge_weights) for a in range(d + 1))
        assert lhs == rhs
        cases += 1
    return cases


def prod_fraction(values):
    out = F(1)
    for val in values:
        out *= val
    return out


def truncation_checks(rng):
    cases = 0
    for n in range(1, 8):
        degree = n * n
        coeff = [F(rng.randrange(-4, 5)) for _ in range(degree + 1)]
        nodes = list(range(degree + 1))
        vals = [sum(c * (F(t) ** k) for k, c in enumerate(coeff)) for t in nodes]
        recovered = solve_linear([[F(t) ** k for k in range(degree + 1)] for t in nodes], vals)
        assert recovered == coeff
        assert sum(recovered[:n + 1]) == sum(coeff[:n + 1])
        cases += 1
    return cases


def main():
    rng = random.Random(20261202)
    summary = {"seed": 20261202, "status": "passed", "scope": "exhaustive small-instance identities; no implementation of the imported fast clique solver"}
    dense_cases = 0
    for n in range(1, 6):
        for r in range(0, 3):
            for _ in range(5):
                U = [[F(rng.randrange(-2, 3)) for _ in range(r)] for i in range(n)]
                V = [[F(rng.randrange(-2, 3)) for _ in range(r)] for i in range(n)]
                D = [[sum(U[i][a] * V[j][a] for a in range(r)) for j in range(n)] for i in range(n)]
                weights = [[[F(rng.randrange(-2, 3)) for d in range(2 * n + 1)] for o in range(2)] for i in range(n)]
                tails = [i for i in range(n) if rng.randrange(2)]
                base = [rng.randrange(2) for _ in range(n)]
                roots = [rng.randrange(2) for _ in range(n)]
                assert dense_completion(tails, base, roots, U, V, weights) == dense_bruteforce(tails, base, roots, D, weights)
                dense_cases += 1
    summary["dense_repeated_head_factorial_cases"] = dense_cases
    full_cases = 0
    total_configs = 0
    examples = []
    for n in range(1, 5):
        for r in range(0, min(n, 2) + 1):
            for trial in range(4):
                # A mix of forest, cyclic, reciprocal, and signed corrections.
                S = [[F(0) for _ in range(n)] for _ in range(n)]
                for i in range(n):
                    for j in range(n):
                        if i != j and (trial >= 2 or abs(i - j) == 1):
                            S[i][j] = F(rng.randrange(-2, 3), rng.randrange(1, 3))
                U = [[F(rng.randrange(-2, 3), rng.randrange(1, 3)) for _ in range(r)] for i in range(n)]
                V = [[F(rng.randrange(-2, 3), rng.randrange(1, 3)) for _ in range(r)] for i in range(n)]
                A = [[S[i][j] + sum(U[i][a] * V[j][a] for a in range(r)) for j in range(n)] for i in range(n)]
                weights = [[[F(rng.randrange(-2, 3), rng.randrange(1, 3)) for d in range(n + 1)] for o in range(2)] for i in range(n)]
                if trial == 0:
                    # Exactly one prescribed root; arbitrary indegree lists.
                    for i in range(n):
                        weights[i][int(i != 0)] = [F(0)] * (n + 1)
                direct = forest_direct(A, weights)
                formula, configs = forest_rank_cycle_formula(S, U, V, weights)
                assert direct == formula, (n, r, trial, direct, formula)
                full_cases += 1
                total_configs += configs
                examples.append({"n": n, "r": r, "trial": trial, "answer": str(direct), "colored_configurations": configs})
    summary["full_rank_cycle_forest_cases"] = full_cases
    summary["colored_configurations_checked"] = total_configs
    summary["degree_moment_separation_cases"] = degree_separation_checks(rng)
    summary["univariate_truncation_cases"] = truncation_checks(rng)
    summary["examples"] = examples
    dest = Path(__file__).with_name("verification.json")
    dest.write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps({key: value for key, value in summary.items() if key != "examples"}, indent=2))


if __name__ == "__main__":
    main()
