#!/usr/bin/env python3
"""Exact finite checks for the tensor-order reduction.

This program checks the new polynomial and sparse-tensor identities using
Python's standard library.  It does not implement asymptotic tensor conversion,
prove the imported Euclidean spectral theorem, or certify an infinite claim.
The mathematical UNSAT gap is supplied by the manuscript's rounding proof.

Run from any working directory.  The JSON report is written beside the paper's
other verification artifacts, or to the path supplied as the first argument.
"""
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import json
import random
import sys


def add(a, b):
    out = dict(a)
    for mon, c in b.items():
        out[mon] = out.get(mon, 0) + c
        if not out[mon]:
            del out[mon]
    return out


def scale(a, c):
    return {mon: c*v for mon, v in a.items() if c*v}


def mul(a, b):
    out = {}
    for x, c in a.items():
        for y, d in b.items():
            mon = tuple(i+j for i, j in zip(x, y))
            out[mon] = out.get(mon, 0) + c*d
    return {mon: c for mon, c in out.items() if c}


def evaluate(p, point):
    total = Fraction(0)
    for mon, c in p.items():
        term = Fraction(c)
        for x, power in zip(point, mon):
            term *= x**power
        total += term
    return total


def penalty_polynomial(n, clauses):
    zero = (0,)*n
    one = {zero: 1}
    variables = []
    for i in range(n):
        mon = list(zero)
        mon[i] = 1
        variables.append({tuple(mon): 4, zero: -6})
    q = {}
    for u in variables:
        defect = add(mul(u, u), scale(one, -1))
        q = add(q, scale(mul(defect, defect), 16))
    for clause in clauses:
        residual = dict(one)
        for i in clause:
            residual = add(residual, variables[i])
        q = add(q, mul(residual, residual))
    return add(scale(q, 2), scale(one, -1))


def direct_penalty(u, clauses):
    return 16*sum((x*x-1)**2 for x in u) + sum(
        (sum(u[i] for i in clause)+1)**2 for clause in clauses)


def models(n, clauses):
    return [bits for bits in product((0, 1), repeat=n)
            if all(sum(bits[i] for i in c) == 1 for c in clauses)]


def split_tensor_polynomials(p):
    n = len(next(iter(p)))
    one2 = {(0,)*n: 2}
    plus = add(one2, {a: c for a, c in p.items() if c > 0})
    minus = add(one2, {a: -c for a, c in p.items() if c < 0})
    return plus, minus


def cube_boundary_polynomial(n):
    zero = (0,)*n
    d = {zero: -2*n}
    for i in range(n):
        linear = list(zero)
        quadratic = list(zero)
        linear[i] = 1
        quadratic[i] = 2
        d[tuple(linear)] = 3
        d[tuple(quadratic)] = -1
    return d


def tensor_sizes(p):
    n = len(next(iter(p)))
    dims = [0]*(n+2)
    nonzeros = 0
    blocks = 0
    for mon, c in p.items():
        degree = sum(mon)
        blocks += c
        nonzeros += c*2**degree
        dims[0] += c*2**degree
        for i, a in enumerate(mon):
            dims[i+1] += c*2**a
        dims[-1] += c
    return {'blocks': blocks, 'nonzeros': nonzeros, 'local_dimensions': dims}


def explicit_sparse_tensor(p):
    """Construct small tagged star tensors without symbolic tensor algebra."""
    n = len(next(iter(p)))
    r = n+2
    offsets = [0]*r
    entries = []
    for mon, c in sorted(p.items()):
        d = sum(mon)
        branch_dims = [2**d] + [2**a for a in mon] + [1]
        for _ in range(c):
            for word in range(2**d):
                coordinates = [word]
                shift = 0
                for a in mon:
                    coordinates.append((word >> shift) & (2**a-1))
                    shift += a
                coordinates.append(0)
                entries.append(tuple(v+o for v, o in zip(coordinates, offsets)))
            offsets = [o+d for o, d in zip(offsets, branch_dims)]
    assert len(set(entries)) == len(entries)
    return offsets, entries


def matrix_rank(matrix, characteristic):
    if not matrix:
        return 0
    a = [[Fraction(x) for x in row] for row in matrix] if characteristic == 0 \
        else [[x % characteristic for x in row] for row in matrix]
    rank = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(rank, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        inverse = 1/a[rank][j] if characteristic == 0 \
            else pow(a[rank][j], -1, characteristic)
        a[rank] = [x*inverse if characteristic == 0 else x*inverse % characteristic
                   for x in a[rank]]
        for i in range(len(a)):
            if i == rank or not a[i][j]:
                continue
            factor = a[i][j]
            a[i] = [x-factor*y if characteristic == 0
                    else (x-factor*y) % characteristic
                    for x, y in zip(a[i], a[rank])]
        rank += 1
        if rank == len(a):
            break
    return rank


def flattening_matrix(entries, side):
    r = len(entries[0])
    other = [i for i in range(r) if i not in side]
    pairs = [(tuple(e[i] for i in side), tuple(e[i] for i in other)) for e in entries]
    rows = {x: i for i, x in enumerate(sorted({x for x, _ in pairs}))}
    cols = {y: i for i, y in enumerate(sorted({y for _, y in pairs}))}
    out = [[0]*len(cols) for _ in rows]
    for x, y in pairs:
        out[rows[x]][cols[y]] += 1
    return out


def check_formula(n, clauses, rng):
    p = penalty_polynomial(n, clauses)
    l1 = sum(abs(c) for c in p.values())
    bound = 313632*n + 1682*len(clauses) + 1
    assert max(map(sum, p)) <= 4
    assert l1 <= bound
    positive, negative = split_tensor_polynomials(p)
    assert add(positive, scale(negative, -1)) == p
    boundary = cube_boundary_polynomial(n)
    hidden = mul(boundary, p)
    hidden_l1 = sum(abs(c) for c in hidden.values())
    assert max(map(sum, hidden)) <= 6
    assert hidden_l1 <= 6*n*l1
    hidden_positive, hidden_negative = split_tensor_polynomials(hidden)
    assert add(hidden_positive, scale(hidden_negative, -1)) == hidden
    hidden_source_sizes = tensor_sizes(hidden_positive)
    hidden_target_sizes = tensor_sizes(hidden_negative)
    assert hidden_source_sizes['local_dimensions'] == hidden_target_sizes['local_dimensions']
    assert max(hidden_source_sizes['local_dimensions']) <= 2+64*hidden_l1
    assert hidden_source_sizes['nonzeros'] <= 2+64*hidden_l1
    assert hidden_target_sizes['nonzeros'] <= 2+64*hidden_l1
    for tensor in (positive, negative):
        sizes = tensor_sizes(tensor)
        assert sizes['nonzeros'] <= 2+16*l1
        assert max(sizes['local_dimensions']) <= 2+16*l1
    for _ in range(12):
        t = [Fraction(rng.randrange(-12, 21), rng.randrange(1, 8)) for _ in range(n)]
        u = [4*x-6 for x in t]
        assert evaluate(p, t) == 2*direct_penalty(u, clauses)-1
        assert evaluate(boundary, t) == sum((x-1)*(2-x) for x in t)
        assert evaluate(hidden, t) == evaluate(boundary, t)*evaluate(p, t)
    satisfiers = models(n, clauses)
    for bits in product((0, 1), repeat=n):
        u = [2*b-1 for b in bits]
        q = direct_penalty(u, clauses)
        assert (q == 0) == (bits in satisfiers)
        t = [Fraction(5+2*b, 4) for b in bits]
        assert evaluate(p, t) == 2*q-1
        if bits in satisfiers:
            assert evaluate(hidden, t) == Fraction(-3*n, 16)
    cut_minimum = min(evaluate(p, t) for t in product((1, 2), repeat=n))
    assert cut_minimum >= 288*n-1
    for t in product((1, 2), repeat=n):
        assert evaluate(boundary, t) == 0
        assert evaluate(hidden_positive, t) == evaluate(hidden_negative, t)
    distinct_witness = None
    if satisfiers:
        bits = satisfiers[0]
        nn = n+len(clauses)
        t = [Fraction(5+2*b, 4)+Fraction(i+1, 512*n*nn)
             for i, b in enumerate(bits)]
        assert len(set(t)) == n
        assert all(1 < x < 2 for x in t)
        q = direct_penalty([4*x-6 for x in t], clauses)
        assert q < Fraction(1, 8)
        assert evaluate(p, t) < Fraction(-3, 4)
        assert evaluate(hidden, t) < 0
        distinct_witness = {'t': list(map(str, t)), 'Q': str(q), 'P': str(evaluate(p, t))}
    return {
        'variables': n, 'clauses': [list(c) for c in clauses],
        'satisfying_assignments': len(satisfiers), 'degree': max(map(sum, p)),
        'coefficient_l1': l1, 'coefficient_l1_bound': bound,
        'minimum_cut_polynomial': str(cut_minimum),
        'source': tensor_sizes(positive), 'target': tensor_sizes(negative),
        'equal_flattenings_companion': {
            'degree': max(map(sum, hidden)), 'coefficient_l1': hidden_l1,
            'coefficient_l1_bound': 6*n*l1,
            'source': hidden_source_sizes, 'target': hidden_target_sizes,
            'cube_vertices_with_equal_ranks': 2**n,
        },
        'distinct_rational_witness': distinct_witness,
    }


def run():
    rng = random.Random(20261202)
    selected = [(3, [(0, 1, 2)]), (4, list(combinations(range(4), 3))),
                (5, [(0, 1, 2), (2, 3, 4)]), (3, [])]
    formula_reports = [check_formula(n, c, rng) for n, c in selected]
    random_counts = {'satisfiable': 0, 'unsatisfiable': 0}
    for _ in range(64):
        n = rng.randrange(3, 7)
        all_clauses = list(combinations(range(n), 3))
        rng.shuffle(all_clauses)
        clauses = all_clauses[:rng.randrange(len(all_clauses)+1)]
        report = check_formula(n, clauses, rng)
        random_counts['satisfiable' if report['satisfying_assignments'] else 'unsatisfiable'] += 1
    # The first UNSAT example gets an independent finite rational grid check.
    n, clauses = selected[1]
    grid = [Fraction(-2), Fraction(-1), Fraction(-1, 2), Fraction(0),
            Fraction(1, 2), Fraction(1), Fraction(2)]
    grid_min = min(direct_penalty(u, clauses) for u in product(grid, repeat=n))
    assert grid_min >= 1
    # Small tensors independently validate sparse block indexing and cut ranks
    # over three fields, rather than materializing the large reduction constants.
    examples = [
        {(0, 0): 2, (1, 0): 1, (0, 2): 1, (1, 1): 3},
        {(0, 0): 2, (2, 1): 1, (0, 1): 2, (3, 0): 1},
    ]
    tensor_reports = []
    for p in examples:
        dims, entries = explicit_sparse_tensor(p)
        sizes = tensor_sizes(p)
        assert dims == sizes['local_dimensions']
        assert len(entries) == sizes['nonzeros']
        tested = 0
        r = len(dims)
        for mask in range(1, 2**r-1):
            side = [i for i in range(r) if mask >> i & 1]
            t = [2 if ((0 in side) != (i+1 in side)) else 1 for i in range(r-2)]
            expected = evaluate(p, t)
            matrix = flattening_matrix(entries, side)
            for characteristic in (0, 2, 3):
                assert matrix_rank(matrix, characteristic) == expected
                tested += 1
        tensor_reports.append({**sizes, 'cut_rank_checks_across_fields': tested})
    return {
        'status': 'PASS', 'date': '2026-12-02',
        'scope': 'Finite exact-arithmetic checks; not formal verification or an implementation of asymptotic tensor conversion.',
        'selected_formulas': formula_reports,
        'random_formula_count': 64, 'random_formula_classification': random_counts,
        'unsat_grid_points': len(grid)**n, 'unsat_grid_minimum_Q': str(grid_min),
        'explicit_sparse_tensor_examples': tensor_reports,
        'checked_identities': [
            'P(t) = 2 Q(4t-6) - 1', 'Degree at most four',
            'Coefficient l1 and sparse-size bounds',
            'Boolean satisfying assignments have Q=0',
            'Every cube vertex passes the strict flattening inequality',
            'Degree-six companion has identical ranks at every cube vertex',
            'Degree-six companion has equal local formats and the exact negative SAT witness',
            'Distinct rational interior witnesses have P<-3/4',
            'Explicit tagged-wire tensor flattening ranks over Q, F2, and F3',
        ],
        'not_checked_by_this_program': [
            'The imported Euclidean spectral-price theorem',
            'Strassen spectral duality', 'Universal UNSAT gap (proved in manuscript)',
            'Historical priority',
        ],
    }


def write_examples(destination):
    """Save compact, exact certificates; do not expand millions of blocks."""
    examples = []
    selected = [('satisfiable_one_clause', 3, [(0, 1, 2)]),
                ('unsatisfiable_four_triples', 4, list(combinations(range(4), 3)))]
    for name, n, clauses in selected:
        p = penalty_polynomial(n, clauses)
        h = mul(cube_boundary_polynomial(n), p)
        record = {'name': name, 'variables': n, 'clauses_zero_based': [list(c) for c in clauses],
                  'satisfying_assignments': [list(bits) for bits in models(n, clauses)]}
        for label, polynomial in [('P', p), ('H', h)]:
            positive, negative = split_tensor_polynomials(polynomial)
            record[label] = {
                'signed_terms': [{'exponents': list(mon), 'coefficient': coefficient}
                                 for mon, coefficient in sorted(polynomial.items())],
                'degree': max(map(sum, polynomial)),
                'coefficient_l1': sum(abs(c) for c in polynomial.values()),
                'source': tensor_sizes(positive), 'target': tensor_sizes(negative),
            }
        examples.append(record)
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(json.dumps({
        'encoding': 'Each signed monomial a*t^e contributes |a| separate tagged direct-sum blocks, each a product of e_i binary wires from central party 0 to variable party i+1. Positive coefficients go to the source and negative coefficients to the target; both additionally receive two scalar blocks. There is one additional anchor party. Coefficients are block multiplicities, not ground-field scalars.',
        'scope': 'Compact exact certificates for the two paper examples; no expanded tensor entries are stored.',
        'examples': examples,
    }, indent=2)+'\n')


if __name__ == '__main__':
    destination = Path(sys.argv[1]) if len(sys.argv) > 1 else \
        Path(__file__).resolve().parents[1]/'verification'/'tensor_order_verification.json'
    destination.parent.mkdir(parents=True, exist_ok=True)
    report = run()
    destination.write_text(json.dumps(report, indent=2)+'\n')
    example_destination = Path(__file__).resolve().parents[1]/'examples'/'tensor_polynomial_examples.json'
    write_examples(example_destination)
    print(json.dumps({'status': report['status'], 'formulas_checked': 68,
                      'explicit_tensor_cut_rank_checks': sum(
                          r['cut_rank_checks_across_fields'] for r in report['explicit_sparse_tensor_examples']),
                      'report': str(destination), 'examples': str(example_destination)}, indent=2))
