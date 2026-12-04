"""Independent exact dense oracle for SchurPatch verification.

This module deliberately knows nothing about trees, LCAs, virtual cores,
or Woodbury updates.  Inverse and determinant use dense Gauss--Jordan;
positive definiteness uses Sylvester's criterion with independent dense
determinants.  Small dimensions only.
"""

from fractions import Fraction
from typing import Iterable, Sequence


def rational_matrix(rows: Sequence[Sequence[object]]) -> tuple[tuple[Fraction, ...], ...]:
    return tuple(tuple(Fraction(x) for x in row) for row in rows)


def determinant(rows: Sequence[Sequence[object]]) -> Fraction:
    a = [list(map(Fraction, row)) for row in rows]
    n = len(a)
    if any(len(row) != n for row in a):
        raise ValueError("matrix must be square")
    result = Fraction(1)
    for col in range(n):
        pivot = next((row for row in range(col, n) if a[row][col]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != col:
            a[pivot], a[col] = a[col], a[pivot]
            result = -result
        p = a[col][col]
        result *= p
        for row in range(col + 1, n):
            factor = a[row][col] / p
            for j in range(col + 1, n):
                a[row][j] -= factor * a[col][j]
            a[row][col] = 0
    return result


def inverse(rows: Sequence[Sequence[object]]) -> tuple[tuple[Fraction, ...], ...]:
    n = len(rows)
    if any(len(row) != n for row in rows):
        raise ValueError("matrix must be square")
    a = [list(map(Fraction, rows[i])) + [Fraction(i == j) for j in range(n)]
         for i in range(n)]
    for col in range(n):
        pivot = next((row for row in range(col, n) if a[row][col]), None)
        if pivot is None:
            raise ValueError("singular matrix")
        a[pivot], a[col] = a[col], a[pivot]
        p = a[col][col]
        a[col] = [x / p for x in a[col]]
        for row in range(n):
            if row == col:
                continue
            factor = a[row][col]
            if factor:
                a[row] = [x - factor*y for x, y in zip(a[row], a[col])]
    return tuple(tuple(row[n:]) for row in a)


def is_positive_definite(rows: Sequence[Sequence[object]]) -> bool:
    a = rational_matrix(rows)
    n = len(a)
    if any(len(row) != n for row in a):
        return False
    if any(a[i][j] != a[j][i] for i in range(n) for j in range(n)):
        return False
    return all(determinant([row[:k] for row in a[:k]]) > 0
               for k in range(1, n + 1))


def set_symmetric_entries(rows: Sequence[Sequence[object]],
                          entries: Iterable[tuple[int, int, object]]
                          ) -> tuple[tuple[Fraction, ...], ...]:
    a = [list(map(Fraction, row)) for row in rows]
    for i, j, value in entries:
        a[i][j] = a[j][i] = Fraction(value)
    return tuple(tuple(row) for row in a)


def add_symmetric_block(rows: Sequence[Sequence[object]],
                        vertices: Sequence[int],
                        block: Sequence[Sequence[object]]
                        ) -> tuple[tuple[Fraction, ...], ...]:
    a = [list(map(Fraction, row)) for row in rows]
    size = len(vertices)
    if len(set(vertices)) != size:
        raise ValueError("block vertices must be distinct")
    if len(block) != size or any(len(row) != size for row in block):
        raise ValueError("wrong block dimension")
    if any(Fraction(block[i][j]) != Fraction(block[j][i])
           for i in range(size) for j in range(size)):
        raise ValueError("block must be symmetric")
    for i, vi in enumerate(vertices):
        for j, vj in enumerate(vertices):
            a[vi][vj] += Fraction(block[i][j])
    return tuple(tuple(row) for row in a)


def gaussian_tree_precision(parents: Sequence[int | None],
                            regression: Sequence[object],
                            innovation_precision: Sequence[object]
                            ) -> tuple[tuple[Fraction, ...], ...]:
    """Build A=sum_i d_i r_i r_i^T, r_i=e_i-lambda_i e_parent.

    Positive innovation precisions make A SPD for a valid rooted tree,
    even with negative/zero regression factors and poor diagonal dominance.
    This builds a dense matrix directly; no inverse-kernel formula is used.
    """
    n = len(parents)
    if len(regression) != n or len(innovation_precision) != n:
        raise ValueError("dimension mismatch")
    if sum(p is None for p in parents) != 1:
        raise ValueError("one root required")
    a = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for i, parent in enumerate(parents):
        d = Fraction(innovation_precision[i])
        if d <= 0:
            raise ValueError("innovation precision must be positive")
        vector = {i: Fraction(1)}
        if parent is not None:
            vector[parent] = -Fraction(regression[i])
        for j, x in vector.items():
            for k, y in vector.items():
                a[j][k] += d * x * y
    return tuple(tuple(row) for row in a)


def self_test() -> None:
    a = rational_matrix(((2, 1), (1, 3)))
    assert determinant(a) == 5
    assert inverse(a) == rational_matrix(((Fraction(3, 5), Fraction(-1, 5)),
                                          (Fraction(-1, 5), Fraction(2, 5))))
    assert is_positive_definite(a)
    assert not is_positive_definite(((-1, 0), (0, -1)))
    assert determinant(((-1, 0), (0, -1))) > 0
    assert not is_positive_definite(((1, 1), (1, 1)))
    tree = gaussian_tree_precision((None, 0, 1), (0, -2, Fraction(1, 3)), (2, 3, 5))
    assert is_positive_definite(tree)
    assert determinant(tree) == 2 * 3 * 5
    inv = inverse(tree)
    for i in range(3):
        for j in range(3):
            assert sum(tree[i][k] * inv[k][j] for k in range(3)) == (i == j)


if __name__ == "__main__":
    self_test()
    print("dense SPD oracle self-check passed")
