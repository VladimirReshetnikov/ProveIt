#!/usr/bin/env python3
"""Exact finite-field certificates for rational tangent data. No dependencies.

A nonzero determinant modulo P implies the associated rational determinant
is nonzero, since every row denominator is prime to P. The general proof is
in paper.tex. Rational t=0 itself is NOT a non-Ramsey configuration.
"""
import argparse
import itertools
import json
import random
from pathlib import Path

P = 1000003


def det(matrix, p=P):
    a = [[x % p for x in row] for row in matrix]
    n = len(a)
    assert all(len(row) == n for row in a)
    value = 1
    for j in range(n):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            value = -value
        z = a[j][j]
        value = value * z % p
        iz = pow(z, -1, p)
        for i in range(j+1, n):
            f = a[i][j] * iz % p
            if f:
                for k in range(j+1, n):
                    a[i][k] = (a[i][k] - f*a[j][k]) % p
                a[i][j] = 0
    return value % p


def rank(matrix, p=P):
    a = [[x % p for x in row] for row in matrix]
    if not a:
        return 0
    k = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(k, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[k], a[pivot] = a[pivot], a[k]
        iz = pow(a[k][j], -1, p)
        for i in range(k+1, len(a)):
            f = a[i][j] * iz % p
            for l in range(j+1, len(a[0])):
                a[i][l] = (a[i][l] - f*a[k][l]) % p
            a[i][j] = 0
        k += 1
        if k == len(a):
            break
    return k


def rows(a, b, p=P):
    d = len(a)+1
    assert len(b) == d-1 and any(b)
    s = sum(z*z for z in a)
    q = 1+s
    assert q % p
    dq = 2*sum(x*y for x, y in zip(a, b))
    u = [q] + [2*x for x in a] + [s-1]
    w = [0] + [2*y*q-2*x*dq for x, y in zip(a,b)] + [2*dq]
    x = [z*pow(q,-1,p)%p for z in u]
    v = [z*pow(q,-2,p)%p for z in w]
    assert x[0] == 1 and v[0] == 0
    assert sum(z*z for z in x[1:]) % p == 1
    assert sum(z*y for z,y in zip(x[1:],v[1:])) % p == 0
    # S: spatial diagonal matrices, then symmetric off-diagonal matrices.
    ij = list(itertools.combinations(range(d+1),2))
    sym = [x[i]*x[i] for i in range(1,d+1)] + [2*x[i]*x[j] for i,j in ij]
    skew = [x[i]*v[j]-x[j]*v[i] for i,j in ij]
    jj = -sum(z*z for z in v[1:])*pow(2,-1,p)
    return x, [z%p for z in sym+skew+[jj]]


def certificate(d, data, p=P):
    n = (d+1)**2
    assert len(data) == n
    affine, jets = zip(*(rows(a,b,p) for a,b in data))
    full = det(jets,p)
    if not full:
        return None
    deleted = [det([r[:-1] for j,r in enumerate(jets) if j != i],p) for i in range(n)]
    if not all(deleted):
        return None
    # Only need all N-1 subsets to affinely span. All d+1 subsets
    # in general position is stronger, but exponential in d. For the
    # finite examples use the exact weaker condition directly.
    aff = [rank([r for j,r in enumerate(affine) if j!=i],p) for i in range(n)]
    if min(aff) != d+1 or len(set(map(tuple,affine))) != n:
        return None
    return {'dimension': d, 'data': data, 'det_full_mod_p':full,
            'det_delete_mod_p':deleted, 'affine_ranks_after_delete':aff}


def generate(d):
    rng = random.Random(1722026+d)
    for trial in range(1, 10000):
        data = [([rng.randrange(-50,51) for _ in range(d-1)],
                 [rng.randrange(-50,51) for _ in range(d-1)]) for _ in range((d+1)**2)]
        if any(not any(b) for a,b in data):
            continue
        c = certificate(d,data)
        if c:
            return c,trial
    raise RuntimeError('no certificate found')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--generate', action='store_true')
    parser.add_argument('--dimensions', type=int, nargs='+', default=[2,3,4,5,6])
    args = parser.parse_args()
    path = Path(__file__).with_name('certificates.json')
    if args.generate:
        cases=[]
        for d in args.dimensions:
            c,trial=generate(d)
            cases.append(c)
            print(f'generated d={d} after {trial} trial(s)')
        path.write_text(json.dumps({'prime':P,'cases':cases}, indent=2)+'\n')
    doc = json.loads(path.read_text())
    assert doc['prime'] == P
    assert all(P % i for i in range(2, int(P**0.5)+1))
    for c in doc['cases']:
        d=c['dimension']
        actual=certificate(d,c['data'])
        assert actual == c
        print(f'd={d}: {len(c["data"])} trajectories; det={c["det_full_mod_p"]} mod {P}; '
              f'all {len(c["data"])} deletion determinants nonzero; affine ranks {d+1}.')
    print('All exact finite certificates verified. The general theorem is proved in the manuscript.')

if __name__ == '__main__':
    main()
