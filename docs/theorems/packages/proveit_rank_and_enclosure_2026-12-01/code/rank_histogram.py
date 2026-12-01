#!/usr/bin/env python3
"""Compute a complete hyperplane-weight histogram from Q + A*B*C.

Uses at most 512 quadratic Gauss sums per fourth Walsh moment; it never
enumerates the 2**n input vectors or hyperplanes. Python standard library.
This is an exact Boolean computation, not an elliptic-curve rank oracle.
Arithmetic interpretation requires the hypotheses stated in the paper.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path

from rank_spectrum import Quadratic, affine_fiber, bits, decode, exact_sum, parity


def gf2_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot in pivots:
                row ^= pivots[pivot]
            else:
                pivots[pivot] = row
                break
    return len(pivots)


def cube_value(forms, x):
    return parity(forms[0] & x) & parity(forms[1] & x) & parity(forms[2] & x)


def folded_quadratic(q, forms):
    """When forms have rank <=2, absorb their product into Q exactly."""
    if gf2_rank(forms) > 2:
        raise ValueError("the product is genuinely cubic")
    lin, rows = q.linear, list(q.rows)
    diagonal = [cube_value(forms, 1 << i) for i in range(q.n)]
    for i, value in enumerate(diagonal):
        lin ^= value << i
    for i in range(q.n):
        for j in range(i):
            value = cube_value(forms, (1 << i) ^ (1 << j)) ^ diagonal[i] ^ diagonal[j]
            if value:
                rows[i] ^= 1 << j
                rows[j] ^= 1 << i
    return Quadratic(q.n, q.constant, lin, tuple(rows))


def walsh_container(q, forms):
    """Find a fixed set of <=5 possible Walsh values, with structural data."""
    if len(forms) != 3 or any(mask < 0 or mask >> q.n for mask in forms):
        raise ValueError("three valid homogeneous form masks are required")
    if gf2_rank(forms) < 3:
        folded = folded_quadratic(q, forms)
        rank = gf2_rank(folded.rows)
        assert rank % 2 == 0
        s = rank // 2
        amplitude = 1 << (q.n - s)
        return sorted({0, amplitude, -amplitude}), {
            "degree_case": "quadratic", "s": s, "amplitude": amplitude
        }

    _, kernel_basis = affine_fiber(q.n, forms, (0, 0, 0))
    restricted = q.restrict(0, kernel_basis)
    rank = gf2_rank(restricted.rows)
    assert rank % 2 == 0
    s = rank // 2
    m = len(kernel_basis)
    _, radical_coordinates = affine_fiber(
        m, tuple(restricted.rows), tuple(0 for _ in range(m))
    )
    radical_images = []
    for coefficients in radical_coordinates:
        actual = 0
        for i in bits(coefficients):
            actual ^= kernel_basis[i]
        radical_images.append(q.bilinear_image(actual))
    t = gf2_rank(radical_images)
    ell = len(radical_coordinates)
    assert q.n == 3 + 2 * s + ell
    assert 0 <= t <= min(3, ell)
    h = 1 << (q.n - 3 - s)
    options = {
        0: {0, 2 * h, -2 * h, 6 * h, -6 * h},
        1: {0, 2 * h, -2 * h, 4 * h, -4 * h},
        2: {0, 2 * h, -2 * h},
        3: {0, h, -h},
    }
    return sorted(options[t]), {
        "degree_case": "cubic", "s": s, "ell": ell, "t": t, "H": h
    }


def moment_quadratic(q, j):
    """Quadratic part of sum_i Q(x_i) + Q(sum_i x_i), k=j-1.

    All linear and same-block quadratic terms cancel. Cross blocks carry
    the polar form of Q. The remaining constant is j*Q(0) in F_2.
    """
    k = j - 1
    total_n = k * q.n
    rows = [0] * total_n
    for left_block in range(k):
        for right_block in range(left_block + 1, k):
            for i in range(q.n):
                for h in bits(q.rows[i]):
                    a = left_block * q.n + i
                    b = right_block * q.n + h
                    rows[a] ^= 1 << b
                    rows[b] ^= 1 << a
    return Quadratic(total_n, q.constant & (j & 1), 0, tuple(rows))


def walsh_moment(q, forms, j):
    """Return sum_a W_q(a)**j exactly, for 0<=j<=4."""
    if not 0 <= j <= 4:
        raise ValueError("only moments zero through four are implemented")
    d = 1 << q.n
    if j == 0:
        return d
    if j == 1:
        return -d if q.constant else d
    if j == 2:
        return d * d
    k = j - 1
    quadratic = moment_quadratic(q, j)
    lifted_forms = tuple(
        form << (block * q.n)
        for block in range(k)
        for form in forms
    )
    total = 0
    for label in range(1 << (3 * k)):
        values = tuple((label >> i) & 1 for i in range(3 * k))
        fiber = affine_fiber(quadratic.n, lifted_forms, values)
        if fiber is None:
            continue
        phase, totals = 0, [0, 0, 0]
        for block in range(k):
            triple = values[3 * block:3 * block + 3]
            phase ^= triple[0] & triple[1] & triple[2]
            for i in range(3):
                totals[i] ^= triple[i]
        phase ^= totals[0] & totals[1] & totals[2]
        base, basis = fiber
        value = quadratic.restrict(base, basis).sign_sum()
        total += -value if phase else value
    return d * total


def solve_vandermonde(values, moments):
    """Exact rational solve; distinct values guarantee invertibility."""
    n = len(values)
    matrix = [
        [Fraction(value ** j) for value in values] + [Fraction(moments[j])]
        for j in range(n)
    ]
    for column in range(n):
        pivot = next(row for row in range(column, n) if matrix[row][column])
        matrix[column], matrix[pivot] = matrix[pivot], matrix[column]
        scalar = matrix[column][column]
        matrix[column] = [entry / scalar for entry in matrix[column]]
        for row in range(n):
            if row == column:
                continue
            scalar = matrix[row][column]
            if scalar:
                matrix[row] = [
                    a - scalar * b for a, b in zip(matrix[row], matrix[column])
                ]
    answer = {}
    for value, row in zip(values, matrix):
        count = row[-1]
        if count.denominator != 1 or count < 0:
            raise ArithmeticError("moment solution is not a nonnegative integer histogram")
        if count:
            answer[value] = int(count)
    return answer


def rank_histogram(q, forms):
    if q.n < 1:
        raise ValueError("the subfield interpretation requires at least one variable")
    values, structure = walsh_container(q, forms)
    moments = [walsh_moment(q, forms, j) for j in range(len(values))]
    full_walsh = solve_vandermonde(values, moments)
    d = 1 << q.n
    if sum(full_walsh.values()) != d:
        raise ArithmeticError("Walsh multiplicities have the wrong total")
    w0 = exact_sum(q, forms)
    total_rank = (d - w0) // 2
    nonzero_frequencies = dict(full_walsh)
    if nonzero_frequencies.get(w0, 0) < 1:
        raise ArithmeticError("zero-frequency coefficient missing from histogram")
    nonzero_frequencies[w0] -= 1
    histogram = Counter()
    for walsh, count in nonzero_frequencies.items():
        if not count:
            continue
        numerator = 2 * total_rank - walsh
        if numerator % 4:
            raise ArithmeticError("nonintegral hyperplane weight")
        histogram[numerator // 4] += count
    if sum(histogram.values()) != d - 1:
        raise ArithmeticError("hyperplane multiplicities have the wrong total")
    if len(histogram) > 5:
        raise ArithmeticError("five-level bound violated")
    return {
        "variables": q.n,
        "base_value": q.constant,
        "total_weight": total_rank,
        "zero_frequency_walsh": w0,
        "structure": structure,
        "walsh_container": values,
        "walsh_moments": moments,
        "walsh_histogram": [
            {"value": key, "count": full_walsh[key]} for key in sorted(full_walsh)
        ],
        "hyperplane_weight_histogram": [
            {"weight": key, "count": histogram[key]} for key in sorted(histogram)
        ],
        "hyperplane_count": d - 1,
        "interpretation": (
            "Exact Boolean weights. Interpret as elliptic ranks only under "
            "the paper's imported minimal-constituent and realization hypotheses."
        ),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, required=True, help="coefficient JSON")
    parser.add_argument("--output", type=Path, help="optional JSON output path")
    args = parser.parse_args()
    q, forms = decode(json.loads(args.input.read_text()))
    output = json.dumps(rank_histogram(q, forms), indent=2) + "\n"
    if args.output:
        args.output.write_text(output)
    else:
        print(output, end="")


if __name__ == "__main__":
    main()

