#!/usr/bin/env python3
"""Finite checks of orthogonality-based residue completion.

This does NOT execute the imported quantum orthogonal-decomposition algorithm.
For small diagonal lattices, a complete known list of integral isometries is
used as an exact-lift oracle, allowing an independent completeness comparison.
All arithmetic is exact. Requires Python 3 and SymPy.
"""
from itertools import combinations, permutations, product
import json
import math
import random
import sys
from pathlib import Path

from sympy import Matrix, eye


def mod_matrix(a, p):
    return tuple(tuple(int(a[i, j]) % p for j in range(a.cols))
                 for i in range(a.rows))


def rank_mod(a, p):
    a = [list(map(lambda x: int(x) % p, row)) for row in a]
    if not a:
        return 0
    row = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(row, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[row], a[pivot] = a[pivot], a[row]
        inv = pow(a[row][col], -1, p)
        a[row] = [(v * inv) % p for v in a[row]]
        for i in range(len(a)):
            if i != row:
                q = a[i][col]
                a[i] = [(x - q * y) % p for x, y in zip(a[i], a[row])]
        row += 1
        if row == len(a):
            break
    return row


def affine_solutions(a, b, n, p):
    """All solutions of Ax=b; enumerate only free coordinates after RREF."""
    rows = [[int(v) % p for v in row] + [int(t) % p]
            for row, t in zip(a, b)]
    pivots = []
    for col in range(n):
        k = len(pivots)
        pivot = next((i for i in range(k, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[k], rows[pivot] = rows[pivot], rows[k]
        inv = pow(rows[k][col], -1, p)
        rows[k] = [(v * inv) % p for v in rows[k]]
        for i in range(len(rows)):
            if i != k:
                q = rows[i][col]
                rows[i] = [(x - q * y) % p for x, y in zip(rows[i], rows[k])]
        pivots.append(col)
    if any(all(v == 0 for v in row[:n]) and row[n] for row in rows):
        return
    free = [j for j in range(n) if j not in pivots]
    for values in product(range(p), repeat=len(free)):
        x = [0] * n
        for j, v in zip(free, values):
            x[j] = v
        for i, j in enumerate(pivots):
            x[j] = (rows[i][n] - sum(rows[i][f] * x[f] for f in free)) % p
        yield tuple(x)


def dot_h(v, h, w, p):
    return sum(v[i] * h[i][j] * w[j]
               for i in range(len(v)) for j in range(len(v))) % p


def finite_completions(g, h, received, erased, p):
    n = len(g)
    known = [j for j in range(n) if j not in erased]
    cols = {j: tuple(received[i][j] for i in range(n)) for j in known}
    if rank_mod(list(cols.values()), p) != len(known):
        return set(), 0
    if any(dot_h(cols[i], h, cols[j], p) != g[i][j]
           for i in known for j in known):
        return set(), 0
    answers = set()
    candidates = 0

    def visit(pos):
        nonlocal candidates
        if pos == len(erased):
            answers.add(tuple(tuple(cols[j][i] for j in range(n)) for i in range(n)))
            return
        j = erased[pos]
        indices = sorted(cols)
        a = [[sum(cols[k][i] * h[i][l] for i in range(n)) % p
              for l in range(n)] for k in indices]
        b = [g[k][j] for k in indices]
        for x in affine_solutions(a, b, n, p):
            candidates += 1
            if dot_h(x, h, x, p) != g[j][j]:
                continue
            if rank_mod([cols[k] for k in indices] + [x], p) != len(indices) + 1:
                continue
            cols[j] = x
            visit(pos + 1)
            del cols[j]

    visit(0)
    return answers, candidates


def signed_automorphisms(h):
    """Complete for the diagonal lattices tested: distinct 1D summands."""
    n = h.rows
    for perm in permutations(range(n)):
        for signs in product((-1, 1), repeat=n):
            a = Matrix.zeros(n)
            for j, i in enumerate(perm):
                a[i, j] = signs[j]
            if a.T * h * a == h:
                yield a


def col_distance(a, b):
    return sum(any(a[i][j] != b[i][j] for i in range(len(a)))
               for j in range(len(a)))


def random_unimodular(n, rng):
    b = eye(n)
    for _ in range(n * 3):
        i, j = rng.sample(range(n), 2)
        b[:, j] += rng.choice((-2, -1, 1, 2)) * b[:, i]
    assert abs(int(b.det())) == 1
    return b


def gluing_matrix(g, h, residue, p):
    r = Matrix(residue)
    top = (g + (p - 1) * r.T * h * r) / p
    assert all(v.q == 1 for v in top)
    return top.row_join((p - 1) * r.T * h).col_join(
        ((p - 1) * h * r).row_join(p * (p - 1) * h))


def test_gluing(g, h, u, p):
    n = g.rows
    r = Matrix(mod_matrix(u, p))
    k = gluing_matrix(g, h, r, p)
    # Coefficient-space columns of graph and complementary summands.
    graph = eye(n).col_join((u - r) / p)
    other = (-(p - 1) * eye(n)).col_join((u + (p - 1) * r) / p)
    change = graph.row_join(other)
    assert all(v.q == 1 for v in change)
    assert abs(int(change.det())) == 1
    expected = g.row_join(Matrix.zeros(n)).col_join(
        Matrix.zeros(n).row_join((p - 1) * g))
    assert change.T * k * change == expected


def main():
    rng = random.Random(20261130)
    rows = []
    cases = 0
    total_completed = 0
    total_lifted = 0
    total_search_candidates = 0
    for diagonal, p, budgets in [
        ([1, 1, 1], 3, [0, 1, 2]),
        ([1, 1, 3], 3, [1, 2]),
        ([3, 3, 3], 3, [1]),
        ([1, 1, 1, 1], 3, [1, 2]),
        ([1, 2, 3], 5, [1, 2]),
    ]:
        n = len(diagonal)
        h_int = Matrix.diag(*diagonal)
        b = random_unimodular(n, rng)
        g_int = b.T * h_int * b
        h = mod_matrix(h_int, p)
        g = mod_matrix(g_int, p)
        d = n - rank_mod(h, p)
        lifts = list(a * b for a in signed_automorphisms(h_int))
        lift_by_residue = {mod_matrix(u, p): u for u in lifts}
        assert len(lift_by_residue) == len(lifts), 'Odd-prime injectivity failed'
        for u in lifts[:5]:
            test_gluing(g_int, h_int, u, p)
        for budget in budgets:
            for trial in range(3):
                chosen = rng.choice(lifts)
                received = [list(row) for row in mod_matrix(chosen, p)]
                for j in rng.sample(range(n), budget):
                    for i in range(n):
                        received[i][j] = rng.randrange(p)
                received = tuple(tuple(row) for row in received)
                completed = set()
                inspected = 0
                max_for_support = 0
                for erased in combinations(range(n), budget):
                    answers, count = finite_completions(g, h, received, erased, p)
                    completed.update(answers)
                    inspected += count
                    max_for_support = max(max_for_support, len(answers))
                    # Universal exact stabilizer estimate (odd characteristic).
                    sharper = 3 * p ** (d * budget + budget * (budget - 1) // 2)
                    assert len(answers) <= sharper
                    if d == 0:
                        assert len(answers) <= 2**budget * p ** (budget * (budget - 1) // 2)
                actual = completed.intersection(lift_by_residue)
                expected = {r for r in lift_by_residue if col_distance(r, received) <= budget}
                assert actual == expected
                assert mod_matrix(chosen, p) in actual
                for r in actual:
                    u = lift_by_residue[r]
                    assert u.T * h_int * u == g_int
                    assert col_distance(r, received) <= budget
                cases += 1
                total_completed += len(completed)
                total_lifted += len(actual)
                total_search_candidates += inspected
                rows.append(dict(n=n, p=p, radical_dimension=d, error_budget=budget,
                                 trial=trial, finite_residues=len(completed),
                                 integral_lifts=len(actual),
                                 maximum_finite_completions_for_one_support=max_for_support,
                                 inspected_affine_vectors=inspected))
    # Independent brute-force audit in rank two: no linear-solving routine
    # is used to construct the reference list of finite-field isometries.
    exhaustive_cases = 0
    p = 3
    for diagonal in ([1, 1], [1, 3], [3, 3]):
        h = mod_matrix(Matrix.diag(*diagonal), p)
        g = h
        all_matrices = [tuple(tuple(z[2*i+j] for j in range(2)) for i in range(2))
                        for z in product(range(p), repeat=4)]
        reference = set()
        for r in all_matrices:
            cols = [tuple(r[i][j] for i in range(2)) for j in range(2)]
            if rank_mod(r, p) == 2 and all(dot_h(cols[i], h, cols[j], p) == g[i][j]
                                              for i in range(2) for j in range(2)):
                reference.add(r)
        for received in all_matrices:
            for budget in range(3):
                actual = set()
                for erased in combinations(range(2), budget):
                    answer, _ = finite_completions(g, h, received, erased, p)
                    actual.update(answer)
                expected = {r for r in reference if col_distance(r, received) <= budget}
                assert actual == expected
                exhaustive_cases += 1
    # A lower bound showing why unique recovery cannot be promised.
    n, budget = 6, 2
    lower_bound = sum(math.comb(n, j) for j in range(budget + 1))
    assert lower_bound == 22
    report = dict(status='all checks passed', seed=20261130, cases=cases,
                  exhaustive_rank_two_cases=exhaustive_cases,
                  finite_residues_across_cases=total_completed,
                  true_lifts_across_cases=total_lifted,
                  inspected_affine_vectors=total_search_candidates,
                  diagonal_sign_ambiguity=dict(n=n, h=budget, guaranteed_list_size=lower_bound),
                  scope='Finite-field completion, exact gluing identities, and exhaustive comparison with known integral automorphisms. No quantum algorithm executed.',
                  cases_detail=rows)
    destination = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('recovery_checks.json')
    destination.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k:v for k,v in report.items() if k != 'cases_detail'}, indent=2))


if __name__ == '__main__':
    main()
