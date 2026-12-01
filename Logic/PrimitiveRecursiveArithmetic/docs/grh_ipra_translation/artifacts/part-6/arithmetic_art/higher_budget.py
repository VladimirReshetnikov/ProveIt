"""Generate and verify left-inverse certificates for higher-degree packet budgets.

The scan tests every monic word using monic division, the deterministic inverse
to the packet's monic convolution. No external algebra package is needed.
"""
import argparse
from functools import lru_cache
import json
from math import isqrt
from pathlib import Path


def monic(word, degree, p):
    row = []
    for _ in range(degree):
        word, digit = divmod(word, p)
        row.append(digit)
    if word:
        raise ValueError("coefficient word outside its declared width")
    return tuple(row + [1])


def divide(poly, divisor, p):
    """Little-endian coefficients, with the divisor's leading one explicit."""
    work = list(poly)
    q = [0] * max(0, len(poly) - len(divisor) + 1)
    for offset in reversed(range(len(q))):
        value = work[offset + len(divisor) - 1]
        q[offset] = value
        for j, coeff in enumerate(divisor):
            work[offset+j] = (work[offset+j] - value*coeff) % p
    return tuple(q), tuple(work[:len(divisor)-1])


@lru_cache(None)
def factors(p, m):
    if p < 2 or any(p % a == 0 for a in range(2, isqrt(p)+1)) or m < 1:
        raise ValueError("a prime modulus and positive degree are required")
    F = monic(p-1, m, p)
    found = []
    for degree in range(1, m+1):
        for word in range(p**degree):
            g = monic(word, degree, p)
            q, r = divide(F, g, p)
            if any(r):
                continue
            if any(not any(divide(g, monic(a, j, p), p)[1])
                   for j in range(1, degree) for a in range(p**j)):
                continue
            found.append((degree, word, q))
    return found


def matrix(p, m, k):
    if k <= 0:
        raise ValueError("the zero layer takes a separate branch")
    labels = []
    columns = []
    for degree, word, cofactor in factors(p, m):
        if k % degree:
            continue
        labels.append([degree, word])
        for j in range(degree):
            columns.append([0]*j + list(cofactor) + [0]*(degree-j-1))
    rows = [[col[i] for col in columns] for i in range(m)]
    return labels, rows


def left_inverse(rows, p):
    m = len(rows)
    d = len(rows[0])
    tab = [r[:] + [int(i == j) for j in range(m)] for i, r in enumerate(rows)]
    for j in range(d):
        pivot = next((k for k in range(j, m) if tab[k][j]), None)
        if pivot is None:
            raise ValueError("dependent columns")
        tab[j], tab[pivot] = tab[pivot], tab[j]
        inv = pow(tab[j][j], p-2, p)
        tab[j] = [(x*inv) % p for x in tab[j]]
        for k in range(m):
            if k != j:
                a = tab[k][j]
                tab[k] = [(x - a*y) % p for x,y in zip(tab[k],tab[j])]
    return [r[d:] for r in tab[:d]]


def verify(obj):
    p, m, k = (obj[key] for key in ("p", "m", "k"))
    labels, B = matrix(p, m, k)
    if obj["labels"] != labels:
        raise ValueError("factor labels differ from the complete monic scan")
    L = obj["left_inverse"]
    D = sum(e for e, _ in labels)
    if len(L) != D or any(len(r) != m for r in L):
        raise ValueError("incorrect dimensions")
    if any(type(x) is not int or not 0 <= x < p for row in L for x in row):
        raise ValueError("noncanonical coefficient")
    for i in range(D):
        for j in range(D):
            if sum(L[i][z]*B[z][j] for z in range(m)) % p != int(i==j):
                raise ValueError("failed left-inverse equality")
    if D > m:
        raise ValueError("degree budget exceeded")
    return D


def generate(p,m,k):
    labels,B = matrix(p,m,k)
    return {"p":p, "m":m, "k":k, "labels":labels, "left_inverse":left_inverse(B,p)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", type=Path)
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    if args.verify:
        examples = json.loads(args.verify.read_text())
    else:
        examples = [generate(p,m,k) for (p,m) in [(2,7),(2,8),(2,12),(3,4),(3,8),(5,4),(7,4)]
                    for k in [1,2,3,6]]
    for example in examples:
        verify(example)
    if args.generate:
        args.generate.write_text(json.dumps(examples, separators=(",", ":"))+"\n")
    print(f"PASS {len(examples)} complete scans and left-inverse certificates.")
    if not args.verify:
        obj = json.loads(json.dumps(examples[0]))
        # The first diagonal entry of a left inverse product must be one.
        obj["left_inverse"][0] = [0]*obj["m"]
        try:
            verify(obj)
        except ValueError as exc:
            if str(exc) != "failed left-inverse equality":
                raise
        else:
            raise ValueError("corrupted certificate was accepted")
        print("PASS rejected a left inverse with a zero first row.")


if __name__ == "__main__":
    main()
