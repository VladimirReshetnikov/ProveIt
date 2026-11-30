#!/usr/bin/env python3
"""Exact checks of the smoothing identity and all real character tables at small moduli."""
from fractions import Fraction as F
from math import gcd
from functools import lru_cache
import argparse


def real_tables(q):
    units = {j for j in range(q) if gcd(j, q) == 1}
    # Every homomorphism to {+1,-1} is trivial on squares. Extend from
    # this subgroup by its index-two cosets in the elementary quotient.
    tables = [{pow(j, 2, q): 1 for j in units}]
    while set(tables[0]) != units:
        a = min(units.difference(tables[0]))
        tables = [
            old | {(a*b) % q: sign*v for b, v in old.items()}
            for old in tables for sign in (1, -1)
        ]
    for table in tables:
        if -1 in table.values():
            row = tuple(table.get(j, 0) for j in range(q))
            assert sum(row) == 0 and row[1 % q] == 1
            assert all(row[i*j % q] == row[i]*row[j] for i in range(q) for j in range(q))
            yield row


@lru_cache(maxsize=32)
def grid(X):
    # X^2 times the convolution weight at b/X, before subtracting X/(3b).
    weights = [0]
    errors = [F(-1, 2)]
    for b in range(1, X+1):
        h = X//b
        value = h*X**2 - b*X*h*(h+1) + b*b*h*(h+1)*(2*h+1)//6
        weights.append(value)
        e = F(value, X**2) - F(X, 3*b)
        assert errors[-1] <= e <= F(-1, 3)
        errors.append(e)
    return weights, errors


def audit(row):
    q = len(row)
    s = 2*q
    X = s*s
    weights, errors = grid(X)
    convolution = [0]*(X+1)
    partial = F(0)
    prefix = 0
    for b in range(1, X+1):
        z = row[b % q]
        prefix += z
        assert 2*abs(prefix) <= q
        partial += F(z, b)
        if z:
            for n in range(b, X+1, b):
                convolution[n] += z
    assert prefix == 0 and min(convolution[1:]) >= 0
    assert all(convolution[k*k] >= 1 for k in range(1, s+1))
    squares = sum((X-k*k)**2 for k in range(1, s+1))
    assert 30*squares == 16*s**5 - 15*s**4 - s
    count = sum((X-n)**2*convolution[n] for n in range(1, X+1))
    assert count >= squares and count == sum(row[b%q]*weights[b] for b in range(1, X+1))
    error = F(count, X*X) - F(X,3)*partial
    abel = sum((errors[b] - errors[b+1])*
               sum(row[j % q] for j in range(1, b%q+1)) for b in range(1, X))
    assert error == abel and abs(error) <= F(q,12)
    cut = partial
    for b in range(X, X+3*q+12):
        if b > X:
            partial += F(row[b % q],b)
        assert abs(partial - cut) <= F(q,2*(X+1))
        assert partial >= F(3,8*q)
    signed_floor = -min(sum(row[j % q] for j in range(1,i+1)) for i in range(q+1))
    n = 2*(1+signed_floor)
    short = n*n
    floor_at_point = F(3,n*n)*(F(8*n,15)-F(1,2)-F(1,30*n**3)
                    -signed_floor*(F(1,2)-F(1,6*n*n)))
    acc = F(0)
    for j in range(1,X+1):
        acc += F(row[j%q],j)
        if j >= short:
            assert acc >= floor_at_point >= F(3,8*(1+signed_floor))
    return X, count, squares


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-modulus',type=int,default=20)
    args = parser.parse_args()
    count = 0
    for q in range(3,args.max_modulus+1):
        for row in real_tables(q):
            X, total, squares = audit(row)
            if q in (3,4,5,8,12):
                print(f'q={q}, table={row}, X={X}, weighted numerator={total}, square contribution={squares}')
            count += 1
    print(f'Passed {count} real nonprincipal tables up to modulus {args.max_modulus}.')
    print('All checks used integer and exact rational arithmetic.')


if __name__ == '__main__':
    main()
