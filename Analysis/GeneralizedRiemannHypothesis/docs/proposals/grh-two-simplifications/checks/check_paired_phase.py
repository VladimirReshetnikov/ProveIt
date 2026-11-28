"""Check the mate-place character for the source's nonorthogonal lattice Gram.

The index order is e_0,...,e_{h-1}, x_0,...,x_{m-2},z,
e*_{h-1},...,e*_0.  The first middle coordinate is the distinguished v.
Only the standard Python library is needed.
"""
from itertools import product
from random import Random


def matmul(a, b, p):
    return [[sum(x*y for x, y in zip(row, col)) % p for col in zip(*b)] for row in a]


def transpose(a):
    return [list(r) for r in zip(*a)]


def identity(d):
    return [[int(i == j) for j in range(d)] for i in range(d)]


def inverse(a, p):
    d = len(a)
    aug = [row[:] + e for row, e in zip(a, identity(d))]
    for i in range(d):
        j = next(j for j in range(i, d) if aug[j][i] % p)
        aug[i], aug[j] = aug[j], aug[i]
        c = pow(aug[i][i], -1, p)
        aug[i] = [c*x % p for x in aug[i]]
        for j in range(d):
            if j != i:
                c = aug[j][i]
                aug[j] = [(x-c*y) % p for x, y in zip(aug[j], aug[i])]
    return [row[d:] for row in aug]


def check(p, h, m, N, exhaustive, trials=260):
    assert m >= 2 and N % p
    d = 2*h+m
    z, v = h+m-1, h
    J = [[0]*d for _ in range(d)]
    for i in range(h):
        J[i][d-1-i] = J[d-1-i][i] = 1
    for i in range(h+1, z):
        J[i][i] = 1
    J[v][z] = J[z][v] = -1 % p
    J[z][z] = -N % p
    Jinv = inverse(J, p)
    levels = [*range(h), *([h]*m), *range(h+1, 2*h+1)]
    positions = [(i,j) for i in range(d) for j in range(d) if levels[i] < levels[j]]
    rng = Random(71320+p+d)
    rows = (product(range(p), repeat=len(positions)) if exhaustive else
            ((rng.randrange(p) for _ in positions) for _ in range(trials)))
    n = 0
    for coefficients in rows:
        g = identity(d)
        for (i, j), val in zip(positions, coefficients):
            g[i][j] = val
        mate = matmul(matmul(Jinv, transpose(inverse(g, p)), p), J, p)
        assert all(mate[i][j] == int(i == j)
                   for i in range(d) for j in range(d) if levels[i] >= levels[j])
        actual = sum(mate[i][i+1] for i in range(h-1)) + mate[h-1][z]
        dual = lambda i: d-1-i
        predicted = (-sum(g[dual(i+1)][dual(i)] for i in range(h-1))
                     + g[v][dual(h-1)] + N*g[z][dual(h-1)])
        assert (actual-predicted) % p == 0
        n += 1
    return n


if __name__ == "__main__":
    assert check(3, 1, 2, 2, True) == 3**5
    assert check(7, 2, 3, 5, False) == 260
    assert check(11, 3, 4, 7, False) == 260
    print("Passed 243 exhaustive and 520 seeded mate-place phase checks.")
