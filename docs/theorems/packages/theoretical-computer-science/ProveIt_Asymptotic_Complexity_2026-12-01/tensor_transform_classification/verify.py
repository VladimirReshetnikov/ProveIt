#!/usr/bin/env python3
"""Exact finite checks for the tensor-transform paper.

Standard library only. This checks finite algebraic reductions, not the imported
asymptotic lower bound or an implementation of the upstream fast transform.
Run: python3 verify.py
"""

from collections import defaultdict
from fractions import Fraction
from itertools import product, combinations
from pathlib import Path
import json
import random


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def matmul(a, b, p):
    rows, mid, cols = len(a), len(b), len(b[0])
    assert len(a[0]) == mid
    out = [[0] * cols for _ in range(rows)]
    for i in range(rows):
        for k in range(mid):
            if a[i][k]:
                for j in range(cols):
                    out[i][j] = (out[i][j] + a[i][k] * b[k][j]) % p
    return out


def rank(a, p):
    b = [row[:] for row in a]
    r = 0
    for c in range(len(b[0])):
        pivot = next((i for i in range(r, len(b)) if b[i][c] % p), None)
        if pivot is None:
            continue
        b[r], b[pivot] = b[pivot], b[r]
        scale = pow(b[r][c], -1, p)
        b[r] = [(x * scale) % p for x in b[r]]
        for i in range(len(b)):
            if i != r and b[i][c]:
                scale = b[i][c]
                b[i] = [(x - scale * y) % p for x, y in zip(b[i], b[r])]
        r += 1
        if r == len(b):
            break
    return r


def inverse(a, p):
    n = len(a)
    b = [row[:] + ident for row, ident in zip(a, eye(n))]
    for c in range(n):
        pivot = next((i for i in range(c, n) if b[i][c] % p), None)
        if pivot is None:
            return None
        b[c], b[pivot] = b[pivot], b[c]
        scale = pow(b[c][c], -1, p)
        b[c] = [(x * scale) % p for x in b[c]]
        for i in range(n):
            if i != c and b[i][c]:
                scale = b[i][c]
                b[i] = [(x - scale * y) % p for x, y in zip(b[i], b[c])]
    return [row[n:] for row in b]


def kron(a, b, p):
    return [[(a[i][j] * b[k][l]) % p
             for j in range(len(a[0])) for l in range(len(b[0]))]
            for i in range(len(a)) for k in range(len(b))]


def tensor(matrices, p):
    out = [[1]]
    for a in matrices:
        out = kron(out, a, p)
    return out


def submatrix(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def monomial(a):
    n = len(a)
    return (all(sum(x != 0 for x in row) == 1 for row in a)
            and all(sum(a[i][j] != 0 for i in range(n)) == 1 for j in range(n)))


def pclean(poly, p):
    return {e: c % p for e, c in poly.items() if c % p}


def padd(a, b, p):
    out = dict(a)
    for e, c in b.items():
        out[e] = out.get(e, 0) + c
    return pclean(out, p)


def pmul(a, b, p):
    out = defaultdict(int)
    for e, c in a.items():
        for f, d in b.items():
            out[e + f] += c * d
    return pclean(out, p)


def pmatmul(a, b, p):
    out = [[{} for _ in range(len(b[0]))] for _ in range(len(a))]
    for i in range(len(a)):
        for k in range(len(b)):
            for j in range(len(b[0])):
                out[i][j] = padd(out[i][j], pmul(a[i][k], b[k][j], p), p)
    return out


def constant_poly_matrix(a, p):
    return [[({0: x % p} if x % p else {}) for x in row] for row in a]


def check_degenerate(a, ainv, p):
    """Multiply actual Laurent matrices, then inspect the t=0 specialization."""
    q = len(a)
    k = next(k for k in range(q) if sum(a[i][k] != 0 for i in range(q)) >= 2)
    u = [a[i][k] for i in range(q)]
    v = ainv[k]
    j = next(j for j in range(q) if v[j])
    i = next(i for i in range(q) if i != j and u[i])
    c = u[i] * v[j] % p
    assert c
    weights = [1] * q
    weights[i], weights[j] = 0, 2
    d = [[({weights[a]: 1} if a == b else {}) for b in range(q)] for a in range(q)]
    dinv = [[({-weights[a]: 1} if a == b else {}) for b in range(q)] for a in range(q)]
    e = constant_poly_matrix(eye(q), p)
    e[k][k][2] = 1
    value = pmatmul(d, constant_poly_matrix(a, p), p)
    value = pmatmul(value, e, p)
    value = pmatmul(value, constant_poly_matrix(ainv, p), p)
    value = pmatmul(value, dinv, p)
    assert all(exp >= 0 for row in value for entry in row for exp in entry)
    limit = [[entry.get(0, 0) for entry in row] for row in value]
    expected = eye(q)
    expected[i][j] = c
    assert limit == expected
    for aidx in range(q):
        for bidx in range(q):
            formula = {0: int(aidx == bidx)}
            exp = 2 + weights[aidx] - weights[bidx]
            formula[exp] = formula.get(exp, 0) + u[aidx] * v[bidx]
            assert value[aidx][bidx] == pclean(formula, p)
    return i, j, c


def check_elimination(a, p):
    """Independent left Gaussian reduction and reverse factor reconstruction."""
    q = len(a)
    b = [row[:] for row in a]
    operations = []
    shear_count = 0
    for c in range(q):
        pivot = next(i for i in range(c, q) if b[i][c])
        if pivot != c:
            e = eye(q)
            e[c], e[pivot] = e[pivot], e[c]
            operations.append(e)
            b = matmul(e, b, p)
        if b[c][c] != 1:
            e = eye(q)
            e[c][c] = pow(b[c][c], -1, p)
            operations.append(e)
            b = matmul(e, b, p)
        for i in range(q):
            if i != c and b[i][c]:
                e = eye(q)
                e[i][c] = -b[i][c] % p
                operations.append(e)
                b = matmul(e, b, p)
                shear_count += 1
    assert b == eye(q)
    assert shear_count <= q * (q - 1)
    rebuild = eye(q)
    for e in operations:
        rebuild = matmul(rebuild, inverse(e, p), p)
    assert rebuild == a


def enumerate_kernels():
    rows = []
    for q, p in [(2, 2), (3, 2), (2, 3), (2, 5)]:
        inv_count = mixed_count = 0
        for entries in product(range(p), repeat=q * q):
            a = [list(entries[q * i:q * (i + 1)]) for i in range(q)]
            ainv = inverse(a, p)
            if ainv is None:
                continue
            inv_count += 1
            assert matmul(a, ainv, p) == eye(q)
            check_elimination(a, p)
            if not monomial(a):
                mixed_count += 1
                check_degenerate(a, ainv, p)
        rows.append({"dimension": q, "prime": p,
                     "invertible_matrices": inv_count,
                     "nonmonomial_degenerations": mixed_count,
                     "all_gaussian_factorizations_checked": True})
    return rows


def block_decomposition_check(qs, pairs, coefficients, p):
    local = []
    local_diag = []
    for q, (i, j), c in zip(qs, pairs, coefficients):
        a = eye(q)
        a[i][j] = c
        local.append(a)
        d = [1] * q
        d[i] = pow(c, -1, p)
        local_diag.append(d)
    full = tensor(local, p)
    coordinates = list(product(*(range(q) for q in qs)))
    scale = []
    blocks = defaultdict(list)
    for flat, coord in enumerate(coordinates):
        key, bits, value = [], [], 1
        for a, q, (i, j), d in zip(coord, qs, pairs, local_diag):
            value = value * d[a] % p
            if a in (j, i):
                key.append((0, 0))
                bits.append(int(a == i))
            else:
                key.append((1, a))
        code = 0
        for b in bits:
            code = 2 * code + b
        blocks[tuple(key)].append((code, flat, len(bits)))
        scale.append(value)
    permutation = []
    dimension_by_active = defaultdict(int)
    expected_blocks = []
    for key in sorted(blocks):
        block = sorted(blocks[key])
        k = block[0][2]
        assert len(block) == 2 ** k
        permutation.extend(item[1] for item in block)
        dimension_by_active[k] += len(block)
        expected_blocks.append((len(permutation) - len(block), k))
    n = len(full)
    expected = [[0] * n for _ in range(n)]
    for start, k in expected_blocks:
        for a in range(2 ** k):
            for b in range(2 ** k):
                expected[start + a][start + b] = int((b & ~a) == 0)
    permuted = [[scale[a] * full[a][b] * pow(scale[b], -1, p) % p
                 for b in permutation] for a in permutation]
    assert permuted == expected
    dist = {0: Fraction(1)}
    for q in qs:
        out = defaultdict(Fraction)
        for k, probability in dist.items():
            out[k] += probability * Fraction(q - 2, q)
            out[k + 1] += probability * Fraction(2, q)
        dist = {k: v for k, v in out.items() if v}
    assert {k: Fraction(v, n) for k, v in dimension_by_active.items()} == dist
    return {"dimensions": qs, "prime": p, "total_dimension": n,
            "dimension_by_active_binary_axes": dict(sorted(dimension_by_active.items())),
            "exact_block_matrix_identity": True,
            "exact_probability_identity": True}


def perfect_matching(matrix):
    n = len(matrix)
    owner = [-1] * n

    def augment(row, seen):
        for col, x in enumerate(matrix[row]):
            if x and col not in seen:
                seen.add(col)
                if owner[col] == -1 or augment(owner[col], seen):
                    owner[col] = row
                    return True
        return False

    assert all(augment(row, set()) for row in range(n))
    return owner  # matched equation for every unknown


def check_feedback_inverse(n, equations, outputs, p):
    s = len(equations)
    count = n + s
    state_coeff = eye(s)
    input_coeff = [[0] * n for _ in range(s)]
    equations_matrix = [[0] * count for _ in range(count)]
    new_input = [[0] * n for _ in range(count)]
    for g, terms in enumerate(equations):
        assert len(terms) <= 2
        equations_matrix[g][n + g] = 1
        for coeff, variable in terms:
            equations_matrix[g][variable] = (equations_matrix[g][variable] - coeff) % p
            if variable < n:
                input_coeff[g][variable] = (input_coeff[g][variable] + coeff) % p
            else:
                state_coeff[g][variable - n] = (state_coeff[g][variable - n] - coeff) % p
    state_inv = inverse(state_coeff, p)
    assert state_inv is not None
    all_transfer = eye(n) + matmul(state_inv, input_coeff, p)
    transfer = []
    for i, (coeff, variable) in enumerate(outputs):
        transfer.append([(coeff * x) % p for x in all_transfer[variable]])
        equations_matrix[s + i][variable] = coeff
        new_input[s + i][i] = 1
    wanted_inverse = inverse(transfer, p)
    assert wanted_inverse is not None
    matching = perfect_matching(equations_matrix)
    feedback = [[0] * count for _ in range(count)]
    forcing = [[0] * n for _ in range(count)]
    for variable, row in enumerate(matching):
        coeff_inv = pow(equations_matrix[row][variable], -1, p)
        for j, coeff in enumerate(equations_matrix[row]):
            if j != variable:
                feedback[variable][j] = -coeff * coeff_inv % p
        for j, coeff in enumerate(new_input[row]):
            forcing[variable][j] = coeff * coeff_inv % p
        assert sum(bool(x) for x in feedback[variable] + forcing[variable]) <= 2
    system = [[(int(i == j) - feedback[i][j]) % p
               for j in range(count)] for i in range(count)]
    system_inv = inverse(system, p)
    assert system_inv is not None
    recovered = matmul(system_inv, forcing, p)[:n]
    assert recovered == wanted_inverse
    return {"inputs": n, "original_states": s,
            "inverse_states": count, "prime": p,
            "every_inverse_equation_binary": True,
            "transfer_equals_inverse": True}


def feedback_checks():
    rng = random.Random(20261201)
    checks = []
    for p in [2, 3, 5, 7]:
        for n in [2, 3, 4]:
            eqs = []
            current = list(range(n))
            for _ in range(2 * n + 3):
                i, j = rng.sample(range(n), 2)
                coeff = rng.randrange(1, p)
                eqs.append([(1, current[i]), (coeff, current[j])])
                current[i] = n + len(eqs) - 1
            checks.append(check_feedback_inverse(n, eqs, [(1, i) for i in current], p))
    for p in [3, 5, 7]:
        # Genuine two-state cycle: z0=x0+z1; z1=x1+2z0.
        checks.append(check_feedback_inverse(2, [[(1, 0), (1, 3)],
                                                   [(1, 1), (2, 2)]],
                                             [(1, 2), (1, 3)], p))
    return checks


def rank_factor(a, p):
    r = rank(a, p)
    assert r > 0
    for rows in combinations(range(len(a)), r):
        for cols in combinations(range(len(a[0])), r):
            c = submatrix(a, rows, cols)
            cinv = inverse(c, p)
            if cinv is not None:
                u = submatrix(a, range(len(a)), cols)
                v = matmul(cinv, submatrix(a, rows, range(len(a[0]))), p)
                assert matmul(u, v, p) == a
                return r, rows, cols, c, u, v
    raise AssertionError("rank minor not found")


def singular_checks():
    records = []
    specimens = {}
    for q, p in [(2, 2), (3, 2), (2, 3)]:
        count = 0
        ranks = defaultdict(int)
        for columns in product([c for c in product(range(p), repeat=q) if any(c)], repeat=q):
            a = [[columns[j][i] for j in range(q)] for i in range(q)]
            r = rank(a, p)
            if r == q:
                continue
            rf = rank_factor(a, p)
            count += 1
            ranks[r] += 1
            specimens.setdefault((q, p, r), (a, rf))
        records.append({"dimension": q, "prime": p,
                        "singular_no_zero_column_matrices": count,
                        "count_by_rank": dict(sorted(ranks.items())),
                        "all_rank_factorizations_and_minors_checked": True})
    # A mixed singular / invertible / singular product, with a nonbinary axis.
    p = 2
    a, fa = specimens[(3, 2, 2)]
    b = [[1, 0], [1, 1]]
    c, fc = specimens[(3, 2, 1)]
    full = tensor([a, b, c], p)
    u = tensor([fa[4], eye(2), fc[4]], p)
    v = tensor([fa[5], eye(2), fc[5]], p)
    middle = tensor([eye(fa[0]), b, eye(fc[0])], p)
    assert matmul(matmul(u, middle, p), v, p) == full
    coordinate_list = list(product(range(3), range(2), range(3)))
    rows = [i for i, x in enumerate(coordinate_list) if x[0] in fa[1] and x[2] in fc[1]]
    cols = [i for i, x in enumerate(coordinate_list) if x[0] in fa[2] and x[2] in fc[2]]
    minor = tensor([fa[3], b, fc[3]], p)
    assert submatrix(full, rows, cols) == minor
    h = fa[0] * 2 * fc[0]
    assert rank(full, p) == h == len(minor)
    assert all(any(row[j] for row in full) for j in range(len(full)))
    return {"enumerations": records,
            "mixed_tensor": {"local_dimensions": [3, 2, 3], "dimension": 18,
                             "rank": h, "rank_factor_composition_identity": True,
                             "coordinate_minor_identity": True,
                             "no_zero_columns": True}}


def aggregation_checks():
    records = []
    for q in [2, 3, 4, 7, 11]:
        for r in [4 * q, 5 * q, 8 * q]:
            dist = {0: Fraction(1)}
            for _ in range(r):
                out = defaultdict(Fraction)
                for k, val in dist.items():
                    out[k] += val * Fraction(q - 2, q)
                    out[k + 1] += val * Fraction(2, q)
                dist = out
            u = r // q
            mass = sum(val for k, val in dist.items() if k >= u)
            assert mass >= Fraction(1, 2)
            assert u >= Fraction(r, 2 * q)
            records.append({"local_dimension": q, "active_axes": r,
                            "threshold": u, "selected_dimension_fraction": str(mass),
                            "at_least_half": True})
    return records


def rank_correction_checks():
    rng = random.Random(246019)
    checks = 0
    for p in [3, 5, 7]:
        for n in [2, 3, 4, 5]:
            for _ in range(10):
                while True:
                    m = [[rng.randrange(p) for _ in range(n)] for _ in range(n)]
                    mi = inverse(m, p)
                    if mi is not None:
                        break
                u = [[rng.randrange(p)] for _ in range(n)]
                v = [[rng.randrange(p) for _ in range(n)]]
                b = matmul(u, v, p)
                x = [[(m[i][j] + b[i][j]) % p for j in range(n)] for i in range(n)]
                xi = inverse(x, p)
                if xi is None:
                    continue
                e = eye(n)
                for i in range(n):
                    e[i][i] = rng.randrange(1, p)
                left = matmul(matmul(x, e, p), xi, p)
                right = matmul(matmul(m, e, p), mi, p)
                diff = [[(left[i][j] - right[i][j]) % p for j in range(n)] for i in range(n)]
                assert rank(diff, p) <= 2 * rank(b, p)
                term1 = matmul(matmul(b, e, p), xi, p)
                inverse_diff = [[(xi[i][j] - mi[i][j]) % p for j in range(n)] for i in range(n)]
                term2 = matmul(matmul(m, e, p), inverse_diff, p)
                assert diff == [[(term1[i][j] + term2[i][j]) % p for j in range(n)] for i in range(n)]
                checks += 1
    return {"exact_randomized_examples_fixed_seed": checks,
            "rank_error_at_most_twice_original": True}


def main():
    report = {
        "status": "passed",
        "arithmetic": "exact finite-field and Fraction arithmetic; fixed seeds",
        "scope": "finite algebraic reductions only; not an asymptotic proof or fast-transform implementation",
        "kernel_enumeration": enumerate_kernels(),
        "binary_block_decompositions": [
            block_decomposition_check([2, 3, 4], [(1, 0), (0, 2), (3, 1)], [1, 1, 1], 2),
            block_decomposition_check([3, 3], [(2, 0), (1, 2)], [2, 1], 3),
            block_decomposition_check([2, 3, 4], [(0, 1), (2, 1), (0, 3)], [4, 2, 3], 5)],
        "feedback_inversion": feedback_checks(),
        "singular_rank_reductions": singular_checks(),
        "dimension_aggregation": aggregation_checks(),
        "rank_corrections": rank_correction_checks(),
    }
    path = Path(__file__).resolve().parent / "verification_results.json"
    path.write_text(json.dumps(report, indent=2) + "\n")
    summary = {
        "status": report["status"],
        "invertible_kernels": sum(x["invertible_matrices"] for x in report["kernel_enumeration"]),
        "nonmonomial_shear_degenerations": sum(x["nonmonomial_degenerations"] for x in report["kernel_enumeration"]),
        "tensor_block_identities": len(report["binary_block_decompositions"]),
        "feedback_inverse_systems": len(report["feedback_inversion"]),
        "singular_rank_factorizations": sum(x["singular_no_zero_column_matrices"]
                                            for x in report["singular_rank_reductions"]["enumerations"]),
        "aggregation_cases": len(report["dimension_aggregation"]),
        "rank_correction_cases": report["rank_corrections"]["exact_randomized_examples_fixed_seed"],
        "report": path.name,
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
