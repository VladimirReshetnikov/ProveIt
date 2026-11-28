#!/usr/bin/env python3
"""Construct the active Bessel frame exactly from separated rational nodes.
Example: python3 bessel_frame.py 0 -2 -3 -4 -5
The returned matrix has entries W[i,j] = entry[i,j]*sqrt(row_square[i]*column_square[j]).
The common positive summand, if present, is appended as an identity matrix.
"""
import argparse
from fractions import Fraction
import json
from math import prod


def bessel_frame(beta, left):
    beta = Fraction(beta)
    left = tuple(map(Fraction, left))
    size = len(left)
    if size < 2 or size % 2 or beta < 0:
        raise ValueError("The left grid must have positive even size and beta must be nonnegative.")
    if any(x - y < 1 for x, y in zip(left, left[1:])) or beta - left[0] < 1:
        raise ValueError("Left nodes must decrease by at least one and lie at least one below beta.")
    d = size // 2 - 1
    p = [Fraction(1)]
    for a in left:
        p = [u - a * v for u, v in zip([0] + p, p + [0])]
    derivative = [prod(a - b for k, b in enumerate(left) if k != i)
                  for i, a in enumerate(left)]
    row_square = [1 / abs(dp * (a - beta)) for dp, a in zip(derivative, left)]
    column_square = [Fraction(1)] * size
    column_square[d] = prod(beta - a for a in left)
    flags = [[a**h * (a - beta) for a in left] for h in range(2*d + 1)]
    columns = flags[:d] + [[Fraction(1)] * size, flags[d]]
    for j in range(d):
        # H_j is the divided difference of the j-th coefficient tail of p.
        h_coeff = [sum(p[l] * beta**(l-j-k-2) for l in range(j+k+2, size+1))
                   for k in range(2*d-j+1)]
        # Subtracting half of the dual Gram block halves just its low coefficients.
        columns.append([-sum((v / 2 if k < d else v) * flags[k][i]
                             for k, v in enumerate(h_coeff)) for i in range(size)])
    labels = [f"w{h}" for h in range(d)] + ["I", f"w{d}"] + [f"y{j}" for j in range(d)]
    return {"entry": list(map(list, zip(*columns))), "row_square": row_square,
            "column_square": column_square, "columns": labels}


def verify(frame):
    """Verify W^T J_a W exactly, with positive square roots kept symbolic."""
    a = frame["entry"]
    row, col = frame["row_square"], frame["column_square"]
    size = len(a)
    d = size // 2 - 1
    for j in range(size):
        for k in range(size):
            target = 0
            if j == k == d:
                target = 1
            elif j == k == d + 1:
                target = -1
            elif min(j, k) < d and max(j, k) == min(j, k) + d + 2:
                target = 1
            value = sum((-1)**i * row[i] * a[i][j] * a[i][k] for i in range(size))
            if value * target < 0 or value**2 * col[j] * col[k] != target**2:
                raise ArithmeticError(f"Gram entry ({j}, {k}) fails.")
    return True


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("beta", type=Fraction)
    parser.add_argument("left", nargs="+", type=Fraction)
    args = parser.parse_args()
    frame = bessel_frame(args.beta, args.left)
    verify(frame)
    print(json.dumps(frame, default=str, indent=2))
