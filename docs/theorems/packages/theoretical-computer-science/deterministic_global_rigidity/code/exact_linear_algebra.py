"""Small exact linear-algebra helpers using only the Python standard library.

These routines prioritize auditability. They are not fast matrix algorithms.
"""

from fractions import Fraction
from functools import reduce
from math import gcd, lcm


def transpose(matrix, ncols=None):
    """Transpose, retaining the requested shape when there are no rows."""
    if matrix:
        return [list(column) for column in zip(*matrix)]
    return [[] for _ in range(ncols or 0)]


def rref(matrix, ncols=None):
    """Return a reduced row echelon matrix and its pivot-column indices."""
    width = len(matrix[0]) if matrix else (ncols or 0)
    if any(len(row) != width for row in matrix):
        raise ValueError("matrix is not rectangular")
    result = [[Fraction(value) for value in row] for row in matrix]
    pivots = []
    target = 0
    for column in range(width):
        pivot = next(
            (row for row in range(target, len(result)) if result[row][column]),
            None,
        )
        if pivot is None:
            continue
        result[target], result[pivot] = result[pivot], result[target]
        divisor = result[target][column]
        result[target] = [value / divisor for value in result[target]]
        for row in range(len(result)):
            if row == target or not result[row][column]:
                continue
            multiplier = result[row][column]
            result[row] = [
                value - multiplier * other
                for value, other in zip(result[row], result[target])
            ]
        pivots.append(column)
        target += 1
        if target == len(result):
            break
    return result, pivots


def rank(matrix, ncols=None):
    return len(rref(matrix, ncols=ncols)[1])


def nullspace(matrix, ncols=None):
    """Return a deterministic rational basis of the right kernel."""
    reduced, pivots = rref(matrix, ncols=ncols)
    width = len(matrix[0]) if matrix else (ncols or 0)
    free = [column for column in range(width) if column not in pivots]
    basis = []
    for column in free:
        vector = [Fraction(0) for _ in range(width)]
        vector[column] = Fraction(1)
        for row, pivot in enumerate(pivots):
            vector[pivot] = -reduced[row][column]
        basis.append(vector)
    return basis


def primitive_integer_vector(vector):
    """Clear denominators and common gcd; choose the first nonzero sign positive."""
    rational = [Fraction(value) for value in vector]
    denominator = reduce(lcm, (value.denominator for value in rational), 1)
    integers = [int(value * denominator) for value in rational]
    divisor = reduce(gcd, (abs(value) for value in integers), 0)
    if divisor:
        integers = [value // divisor for value in integers]
        if next(value for value in integers if value) < 0:
            integers = [-value for value in integers]
    return integers


def rigidity_matrix(n, dimension, edges, positions):
    """The conventional rigidity matrix without the inessential factor two."""
    result = []
    for left, right in edges:
        row = [Fraction(0) for _ in range(n * dimension)]
        for coordinate in range(dimension):
            difference = positions[left][coordinate] - positions[right][coordinate]
            row[left * dimension + coordinate] = difference
            row[right * dimension + coordinate] = -difference
        result.append(row)
    return result


def stress_matrix(n, edges, stress):
    """Omega_ij=-omega_ij off the diagonal; every row sums to zero."""
    result = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for (left, right), weight in zip(edges, stress):
        result[left][left] += weight
        result[right][right] += weight
        result[left][right] -= weight
        result[right][left] -= weight
    return result


def equilibrium_residual(rigidity, stress, ncols):
    return [
        sum((row[column] * weight for row, weight in zip(rigidity, stress)), Fraction(0))
        for column in range(ncols)
    ]
