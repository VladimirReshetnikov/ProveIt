"""Exact reference algorithms for the banded-scalar manuscript.

All scalar arithmetic is rational.  Dense products use the schoolbook algorithm;
this code checks the reductions, not the imported fast multiplication algorithm.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import permutations


@dataclass(frozen=True)
class Jet:
    """R[a,b,c]/(a^2,b^2,c^2); mask bits index the square-free monomials."""
    coef: tuple

    def __init__(self, value=0):
        if isinstance(value, Jet):
            values = value.coef
        elif isinstance(value, (tuple, list)):
            if len(value) != 8:
                raise ValueError("a jet has eight coefficients")
            values = tuple(F(x) for x in value)
        else:
            values = (F(value),) + (F(0),) * 7
        object.__setattr__(self, "coef", values)

    @staticmethod
    def variable(bit, value=1):
        values = [F(0)] * 8
        values[1 << bit] = F(value)
        return Jet(values)

    def __add__(self, other):
        other = Jet(other)
        return Jet(tuple(x+y for x, y in zip(self.coef, other.coef)))

    __radd__ = __add__

    def __neg__(self):
        return Jet(tuple(-x for x in self.coef))

    def __sub__(self, other):
        return self + (-Jet(other))

    def __rsub__(self, other):
        return Jet(other) - self

    def __mul__(self, other):
        other = Jet(other)
        values = [F(0)] * 8
        for i, x in enumerate(self.coef):
            for j, y in enumerate(other.coef):
                if not (i & j):
                    values[i | j] += x*y
        return Jet(values)

    __rmul__ = __mul__

    def reciprocal(self):
        c = self.coef[0]
        if c == 0:
            raise ZeroDivisionError("jet is not a unit")
        u = (self - c) * (1/c)
        return (1 - u + u*u - u*u*u) * (1/c)

    def __truediv__(self, other):
        return self * Jet(other).reciprocal()

    def __rtruediv__(self, other):
        return Jet(other) * self.reciprocal()

    def unit(self):
        return self.coef[0] != 0

    def log_without_constant(self):
        """Derivatives of log(self); the transcendental constant is omitted."""
        if self.coef[0] <= 0:
            raise ValueError("positive constant required")
        u = self * (1/self.coef[0]) - 1
        return u - u*u*F(1, 2) + u*u*u*F(1, 3)

    def inverse_sqrt_at_one(self):
        if self.coef[0] != 1:
            raise ValueError("constant must be one")
        u = self-1
        return 1-u*F(1, 2)+u*u*F(3, 8)-u*u*u*F(5, 16)


def eye(n, scalar=F):
    return [[scalar(int(i == j)) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def matmul(a, b):
    if len(a[0]) != len(b):
        raise ValueError("incompatible dimensions")
    return [[sum((a[i][k]*b[k][j] for k in range(len(b))), 0)
             for j in range(len(b[0]))] for i in range(len(a))]


def add(a, b):
    return [[x+y for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def subtract(a, b):
    return [[x-y for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def trace(a):
    return sum((a[i][i] for i in range(len(a))), 0)


def inverse_and_det(a):
    """Gauss--Jordan over Fractions or unit-pivot jets, with exact pivoting."""
    n = len(a)
    scalar = Jet if isinstance(a[0][0], Jet) else F
    rows = [list(row) + ident for row, ident in zip(a, eye(n, scalar))]
    det = scalar(1)
    for k in range(n):
        def nonzero(value):
            return value.unit() if isinstance(value, Jet) else value != 0
        pivot = next((i for i in range(k, n) if nonzero(rows[i][k])), None)
        if pivot is None:
            raise ValueError("singular matrix or non-unit formal pivot")
        if pivot != k:
            rows[k], rows[pivot] = rows[pivot], rows[k]
            det = -det
        value = rows[k][k]
        det *= value
        rows[k] = [x/value for x in rows[k]]
        for i in range(n):
            if i != k:
                value = rows[i][k]
                rows[i] = [x-value*y for x, y in zip(rows[i], rows[k])]
    return [row[n:] for row in rows], det


def bareiss_det(a):
    """Independent fraction-free determinant implementation for rational input."""
    n = len(a)
    if n == 1:
        return a[0][0]
    b = [[F(x) for x in row] for row in a]
    prev, sign = F(1), 1
    for k in range(n-1):
        pivot = next((i for i in range(k, n) if b[i][k]), None)
        if pivot is None:
            return F(0)
        if pivot != k:
            b[k], b[pivot] = b[pivot], b[k]
            sign *= -1
        for i in range(k+1, n):
            for j in range(k+1, n):
                b[i][j] = (b[k][k]*b[i][j]-b[i][k]*b[k][j])/prev
        prev = b[k][k]
        for i in range(k+1, n):
            b[i][k] = F(0)
    return sign*b[-1][-1]


def permutation_det(a):
    """Independent Leibniz expansion, for very small jet matrices only."""
    n = len(a)
    total = Jet(0)
    for p in permutations(range(n)):
        inversions = sum(p[i] > p[j] for i in range(n) for j in range(i+1, n))
        term = Jet(-1 if inversions % 2 else 1)
        for i in range(n):
            term *= a[i][p[i]]
        total += term
    return total


def triangle_jets(triples):
    """Direct sum of rectangular symmetric triangle gadgets at the identity.

    Each triple is X(p by q), Y(q by r), Z(r by p).
    """
    sizes = [(len(x), len(y), len(z)) for x, y, z in triples]
    a = eye(sum(sum(size) for size in sizes), Jet)
    offset = 0
    for (x, y, z), (p, q, r) in zip(triples, sizes):
        if any(len(row) != q for row in x) or any(len(row) != r for row in y):
            raise ValueError("bad X or Y shape")
        if any(len(row) != p for row in z):
            raise ValueError("bad Z shape")
        for i in range(p):
            for j in range(q):
                a[offset+i][offset+p+j] = Jet.variable(0, x[i][j])
                a[offset+p+j][offset+i] = Jet.variable(0, x[i][j])
        for j in range(q):
            for k in range(r):
                a[offset+p+j][offset+p+q+k] = Jet.variable(1, y[j][k])
                a[offset+p+q+k][offset+p+j] = Jet.variable(1, y[j][k])
        for k in range(r):
            for i in range(p):
                a[offset+p+q+k][offset+i] = Jet.variable(2, z[k][i])
                a[offset+i][offset+p+q+k] = Jet.variable(2, z[k][i])
        offset += p+q+r
    return a


def block_ldl_statistics(a, bandwidth):
    """Return determinant and inverse diagonal blocks via the paper's recurrence.

    The input must be SPD and have the stated half-bandwidth.  The reference
    implementation validates the bandwidth, not positive definiteness.
    """
    n = len(a)
    if bandwidth < 1:
        raise ValueError("half-bandwidth must be positive")
    if any(a[i][j] != 0 for i in range(n) for j in range(n)
           if abs(i-j) > bandwidth):
        raise ValueError("bandwidth promise violated")
    ranges = [range(i, min(n, i+bandwidth)) for i in range(0, n, bandwidth)]
    def block(rows, cols):
        return [[a[i][j] for j in cols] for i in rows]
    diagonals = [block(r, r) for r in ranges]
    upper = [block(ranges[i], ranges[i+1]) for i in range(len(ranges)-1)]
    s_inv, e_blocks = [], []
    determinant = F(1)
    schur = diagonals[0]
    for i in range(len(ranges)):
        inv, det = inverse_and_det(schur)
        s_inv.append(inv)
        determinant *= det
        if i+1 < len(ranges):
            e = matmul(inv, upper[i])
            e_blocks.append(e)
            schur = subtract(diagonals[i+1], matmul(transpose(upper[i]), e))
    inverse_diagonal_blocks = [None] * len(ranges)
    inverse_diagonal_blocks[-1] = s_inv[-1]
    for i in range(len(ranges)-2, -1, -1):
        tail = matmul(matmul(e_blocks[i], inverse_diagonal_blocks[i+1]),
                      transpose(e_blocks[i]))
        inverse_diagonal_blocks[i] = add(s_inv[i], tail)
    return determinant, inverse_diagonal_blocks, ranges


def gram_jets(u, v, w, t, extra_column=False):
    """X=[[alpha U,beta V],[t I,gamma W]], then I+X^T X in the jet algebra."""
    p, k = len(u), len(w)
    if any(len(row) != k for row in u+v+w) or len(v) != p:
        raise ValueError("inconsistent Gram gadget shapes")
    columns = 2*k+int(extra_column)
    x = [[Jet(0) for _ in range(columns)] for _ in range(p+k)]
    for i in range(p):
        for j in range(k):
            x[i][j] = Jet.variable(0, u[i][j])
            x[i][k+j] = Jet.variable(1, v[i][j])
    for i in range(k):
        x[p+i][i] = Jet(t)
        for j in range(k):
            x[p+i][k+j] = Jet.variable(2, w[i][j])
    return add(eye(columns, Jet), matmul(transpose(x), x))
