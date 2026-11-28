#!/usr/bin/env python3
"""Output x = W_inverse @ P_star as two exact rational/radical matrix factors.

Run: python3 bessel_conjugator.py 0 -2 -3 -4 -5
Add --common k to append k standard positive coordinates to both spaces.
Run --self-test for reproducible exact checks.
"""
import argparse
from fractions import Fraction as Q
from math import isqrt
import json
import sys

sys.dont_write_bytecode = True
from bessel_frame import bessel_frame, verify


def factor(entries, row, column):
    return {"entry": entries, "row_square": row, "column_square": column}


def transpose(a):
    return factor(list(map(list, zip(*a["entry"]))), a["column_square"], a["row_square"])


def exact_sqrt(x):
    x = Q(x)
    a, b = isqrt(x.numerator), isqrt(x.denominator)
    if a*a != x.numerator or b*b != x.denominator:
        raise ArithmeticError("Expected an exact rational inner scale.")
    return Q(a, b)


def verify_product(a, b, target, twist=None):
    """Test a @ J @ b == target, with J a signed permutation (identity by default)."""
    n = len(target)
    if twist is None:
        twist = [(k, 1) for k in range(n)]
    if any(q <= 0 for t in (a,b) for key in ("row_square","column_square") for q in t[key]):
        raise ArithmeticError("A matrix factor has a nonpositive scale.")
    inners = [sign*exact_sqrt(a["column_square"][k]*b["row_square"][l])
              for k,(l,sign) in enumerate(twist)]
    for i in range(n):
        for j in range(n):
            s = sum(a["entry"][i][k]*inners[k]*b["entry"][l][j]
                    for k,(l,_) in enumerate(twist))
            t = target[i][j]
            if s*t < 0 or s*s*a["row_square"][i]*b["column_square"][j] != t*t:
                raise ArithmeticError(f"Matrix identity failed at ({i},{j}).")


def construct(beta, left, common=0):
    if common < 0:
        raise ValueError("The common positive dimension must be nonnegative.")
    active = bessel_frame(beta, left)
    verify(active)
    L = len(active["columns"])
    d = L//2-1
    n = L+common
    eye = [[int(i==j) for j in range(n)] for i in range(n)]
    W = factor([list(row)+[0]*common for row in active["entry"]] + eye[L:],
               active["row_square"]+[1]*common, active["column_square"]+[1]*common)
    # J_1 interchanges the two halves of each hyperbolic pair. J_epsilon
    # alternates on the active coordinates; the appended common block is positive.
    perm = list(range(n))
    signs = [1]*n
    signs[d+1] = -1
    for j in range(d):
        perm[j], perm[d+2+j] = d+2+j, j
    eps = [(-1)**i for i in range(L)] + [1]*common
    inv_W = factor([[signs[j]*eps[i]*W["entry"][i][perm[j]] for i in range(n)]
                    for j in range(n)],
                   [W["column_square"][perm[j]] for j in range(n)], W["row_square"])
    # P* reads the plus and minus Euclidean-unit eigenvectors of each hyperbolic
    # block. The last active plus/minus pair reads the positive line and center.
    rows = [[0]*n for _ in range(n)]
    for j in range(d):
        rows[2*j][j] = rows[2*j][d+2+j] = 1
        rows[2*j+1][j], rows[2*j+1][d+2+j] = 1,-1
    rows[2*d][d] = rows[2*d+1][d+1] = 1
    rows[L:] = eye[L:]
    P_star = factor(rows, [Q(1,2)]*(2*d)+[1]*(2+common), [1]*n)
    P = transpose(P_star)

    # Both inverse identities, Euclidean unitarity in both directions, and the sign
    # frame identity. In particular x P W = inv_W (P* P) W = I exactly.
    verify_product(inv_W, W, eye)
    verify_product(W, inv_W, eye)
    verify_product(P_star, P, eye)
    verify_product(P, P_star, eye)
    J_eps = [[eps[i]*v for v in row] for i,row in enumerate(eye)]
    verify_product(P_star, P, J_eps, list(zip(perm,signs)))
    common_names = [f"X{j}" for j in range(common)]
    indices = [f"e{j}" for j in range(d)]+["I","center"]+[f"dual{j}" for j in range(d)]
    return {
        "formula": "x = W_inverse @ P_star",
        "factor_encoding": "M[i,j] = entry[i][j] * sqrt(row_square[i] * column_square[j]); square roots are positive; rational strings are exact.",
        "physical_indices": indices+common_names,
        "sign_indices": [f"a{i}" for i in range(L)]+common_names,
        "W_inverse": inv_W,
        "P_star": P_star,
    }


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--common", type=int, default=0, metavar="k")
    cli.add_argument("--self-test", action="store_true")
    cli.add_argument("beta", type=Q, nargs="?")
    cli.add_argument("left", type=Q, nargs="*")
    args = cli.parse_args()
    if args.self_test:
        counts = 0
        entries = 0
        for n in range(1,7):
            for h in (1,2,4):
                beta = Q(h,3)
                left = [Q(-h*(i+1))-Q(i,7) for i in range(2*n)]
                for common in (0,1,3):
                    construct(beta, left, common)
                    counts += 1
                    entries += 5*(2*n+common)**2
        print(f"{counts} exact conjugators; sizes 2 through 15, common dimensions 0, 1, 3.")
        print(f"{entries} entries verified across W_inverse W, W W_inverse, P* P, P P*, P* J1 P.")
        print("PASS: x P W is the identity by the checked factor equations.")
    else:
        if args.beta is None or not args.left:
            cli.error("supply beta followed by the ordered left nodes")
        try:
            result = construct(args.beta, args.left, args.common)
        except ValueError as exc:
            cli.error(str(exc))
        print(json.dumps(result, default=str, indent=2))


if __name__ == "__main__":
    main()
