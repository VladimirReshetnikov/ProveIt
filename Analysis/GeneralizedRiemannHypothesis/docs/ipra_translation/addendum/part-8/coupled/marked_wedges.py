"""Exact exterior-space selection for labelled columns and a block budget.

Coordinates use the ascending exterior basis. The elimination vectors live
only inside Span. Every basis record kept for subsequent products is an actual
word/subset witness. The driver uses small rational matrices.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb


@lru_cache(None)
def indices(v, h):
    return tuple(combinations(range(v), h))


def det(rows):
    n = len(rows)
    if n == 0:
        return Q(1)
    a = [list(map(Q, row)) for row in rows]
    value = Q(1)
    for j in range(n):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            return Q(0)
        if j != pivot:
            a[j], a[pivot] = a[pivot], a[j]
            value = -value
        scale = a[j][j]
        value *= scale
        for i in range(j + 1, n):
            m = a[i][j] / scale
            for k in range(j + 1, n):
                a[i][k] -= m * a[j][k]
    return value


def act(matrix, x):
    return tuple(sum(a*b for a, b in zip(row, x)) for row in matrix)


def compound(matrix, h):
    labels = indices(len(matrix), h)
    return tuple(tuple(det([[matrix[i][j] for j in col] for i in row])
                       for col in labels) for row in labels)


def minors(v, columns):
    return tuple(det([[x[i] for x in columns] for i in row])
                 for row in indices(v, len(columns)))


@lru_cache(None)
def shuffle_table(v, h, k):
    combined = {row: i for i, row in enumerate(indices(v, h+k))}
    table = []
    for i, row in enumerate(indices(v, h)):
        for j, col in enumerate(indices(v, k)):
            if set(row).isdisjoint(col):
                parity = sum(a > b for a in row for b in col) % 2
                table.append((combined[tuple(sorted(row+col))], i, j, 1-2*parity))
    return table


def wedge(v, h, k, x, y):
    z = [Q(0)] * comb(v, h+k)
    for pos, i, j, sign in shuffle_table(v, h, k):
        z[pos] += sign*x[i]*y[j]
    return tuple(z)


def square_tensor(x):
    return tuple(a*b for a in x for b in x)


def act_lift(matrix, x, power):
    if power == 1:
        return act(matrix, x)
    k = len(matrix)
    # Conjugation by a rational matrix, with transpose on the other side.
    left = [act(matrix, x[j::k]) for j in range(k)]
    return tuple(t for i in range(k) for t in act(matrix, [col[i] for col in left]))


def combine(v, h, k, x, y, power):
    if power == 1:
        return wedge(v, h, k, x, y)
    dx, dy, dz = comb(v, h), comb(v, k), comb(v, h+k)
    z = [Q(0)] * (dz*dz)
    table = shuffle_table(v, h, k)
    for p, i, j, a in table:
        for q, u, w, b in table:
            z[p*dz+q] += a*b*x[i*dx+u]*y[j*dy+w]
    return tuple(z)


@dataclass(frozen=True)
class Witness:
    vector: tuple
    blocks: tuple


class Span:
    def __init__(self):
        self.rows = {}
        self.witnesses = []

    def add(self, witness):
        residual = list(map(Q, witness.vector))
        for col, row in sorted(self.rows.items()):
            if residual[col]:
                multiplier = residual[col]
                residual = [a-multiplier*b for a, b in zip(residual, row)]
        pivot = next((i for i, a in enumerate(residual) if a), None)
        if pivot is None:
            return False
        self.rows[pivot] = tuple(a/residual[pivot] for a in residual)
        self.witnesses.append(witness)
        return True


def block_orbits(v, columns, generators, n, power):
    if power not in (1, 2):
        raise ValueError("The reference implementation supports one or two simultaneous tests")
    out = {0: Span()}
    out[0].add(Witness((Q(1),), ()))
    for h in range(1, min(len(columns), n)+1):
        orbit = Span()
        matrices = [compound(g, h) for g in generators]
        for cols in combinations(range(len(columns)), h):
            z = minors(v, [columns[i] for i in cols])
            orbit.add(Witness(z if power == 1 else square_tensor(z), (((), cols),)))
        # Appending only independent records builds a basis of the stable span.
        for item in orbit.witnesses:
            (word, cols), = item.blocks
            for letter, mat in enumerate(matrices):
                z = act_lift(mat, item.vector, power)
                orbit.add(Witness(z, ((word+(letter,), cols),)))
        out[h] = orbit
    return out


def reachable(v, columns, generators, n, blocks, power=1):
    """Return a basis made of actual tuples, as attainable with <=blocks groups."""
    orbits = block_orbits(v, columns, generators, n, power)
    current = {0: orbits[0]}
    for _ in range(min(blocks, n)):
        following = {}
        for h, old in current.items():
            for k, orbit in orbits.items():
                if h+k > n:
                    continue
                target = following.setdefault(h+k, Span())
                for u, z in product(old.witnesses, orbit.witnesses):
                    target.add(Witness(combine(v, h, k, u.vector, z.vector, power),
                                       u.blocks+z.blocks))
        current = following
    return current.get(n, Span())


def recover(v, columns, generators, record):
    selected = []
    for word, cols in record.blocks:
        for i in cols:
            x = columns[i]
            for letter in word:
                x = act(generators[letter], x)
            selected.append(x)
    return minors(v, selected)


def witness_for_row(space, row):
    return next((w for w in space.witnesses
                 if sum(a*b for a, b in zip(row, w.vector))), None)
