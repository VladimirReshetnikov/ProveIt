#!/usr/bin/env python3
"""Exact checks for the polynomial-translate circle configurations.

Run with Python 3 and SymPy. All determinant and interpolation calculations use
integers or rational numbers. The eight-cubic certificate is checked as a
two-variable polynomial identity by a grid large enough to determine it.
"""

from fractions import Fraction
from itertools import product

from sympy import Matrix, Rational, expand, symbols


def determinant(rows):
    """Bareiss fraction-free determinant over the integers."""
    a = [list(row) for row in rows]
    sign, divisor = 1, 1
    for k in range(len(a) - 1):
        pivot_row = next((i for i in range(k, len(a)) if a[i][k]), None)
        if pivot_row is None:
            return 0
        if pivot_row != k:
            a[k], a[pivot_row] = a[pivot_row], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, len(a)):
            multiplier = a[i][k]
            for j in range(k + 1, len(a)):
                value = a[i][j] * pivot - multiplier * a[k][j]
                a[i][j] = value // divisor
            a[i][k] = 0
        divisor = pivot
    return sign * a[-1][-1]


def quadratic_identities():
    t, s, a, b, c, d, u, x, y = symbols("t s a b c d u x y")
    delta = t - s
    relation = (x - y) ** 2 - 2 * delta**2 * (x + y) + delta**4
    assert expand(relation.subs({x: (t + a)**2, y: (s + a)**2})) == 0
    assert expand(relation.subs(s, t) - (x - y)**2) == 0
    numerator = (u + a + c) * (u + b + d)
    denominator = (u + a + d) * (u + b + c)
    assert expand(numerator - denominator - (a - b) * (d - c)) == 0
    # A degree-two circle covering also gives the explicit dense example.
    va, vb, vc, vd = (t + shift for shift in (a, b, c, d))
    assert expand((1+va*vc)*(1+vb*vd) - (1+va*vd)*(1+vb*vc)
                  - (a-b)*(c-d)) == 0
    # Both quadratics in u are monic. Their difference is nonzero for distinct
    # shifts, so their quotient cannot be constant.
    print("Quadratic tensor, diagonal specialization, and cross-ratio identities: PASS")


def cubic_divided_row(t, h, shift):
    """The five ordinary, three first divided, and one second divided columns."""
    u = t + shift
    x, y = u**3, (u + h)**3
    slope = 3 * u**2 + 3 * u * h + h**2  # (y-x)/h, also defined at h=0
    return [1, x, x*y, x*x*y, x*x*y*y, slope, (x+y)*slope, x*y*slope, slope**2]


def eight_cubic_certificate():
    """Check an explicit adjugate certificate for shifts 0,...,7.

    Let M be the first eight divided columns, v the last one, D=det(M),
    and d[j]=det(M with column j replaced by v). The certificate is
        D*(X-Y)^2 - h^2*sum(d[j]*B[j]) - h*sum(d[5+j]*A[j]),
    with ordinary columns B=(1,X,XY,X^2 Y,X^2 Y^2) and
    A=(Y-X,Y^2-X^2,XY(Y-X)). Its eight evaluations divided by h^2
    are D*v - M*d. The total degrees of the nine divided columns in
    (t,h) are bounded by (0,3,6,9,12,2,5,8,4). Every residual therefore
    has total degree <= 49, hence degree <= 49 in either variable.
    """
    degrees = [0, 3, 6, 9, 12, 2, 5, 8, 4]
    degree_bound = sum(degrees)
    assert degree_bound == 49
    for t, h in product(range(degree_bound + 1), repeat=2):
        rows = [cubic_divided_row(t, h, i) for i in range(8)]
        matrix = [row[:8] for row in rows]
        target = [row[8] for row in rows]
        det = determinant(matrix)
        cofactors = []
        for j in range(8):
            replaced = [row[:j] + [value] + row[j+1:]
                        for row, value in zip(matrix, target)]
            cofactors.append(determinant(replaced))
        for row, value in zip(matrix, target):
            assert det * value == sum(a*b for a, b in zip(row, cofactors))
    diagonal_det = determinant([cubic_divided_row(1, 0, i)[:8] for i in range(8)])
    assert diagonal_det != 0
    print(f"Eight cubic shifts: all eight polynomial residuals vanish on the full "
          f"50 x 50 determining grid; det M(1,0) = {diagonal_det}.")


def integer_sample_polynomial(values):
    """Newton forward interpolation at consecutive integers, low degree first."""
    coefficients = [Fraction(0)] * len(values)
    basis = [Fraction(1)]
    differences = list(values)
    for k in range(len(values)):
        for j, value in enumerate(basis):
            coefficients[j] += differences[0] * value
        differences = [b-a for a, b in zip(differences, differences[1:])]
        enlarged = [Fraction(0)] * (len(basis) + 1)
        for j, value in enumerate(basis):
            enlarged[j] -= Fraction(k, k+1) * value
            enlarged[j+1] += value / (k+1)
        basis = enlarged
    return coefficients


def nine_cubic_obstruction():
    """Compute the raw 9 x 9 determinant at T=1, S=1+h as an exact polynomial."""
    powers = list(product(range(3), repeat=2))
    # Each entry in column (i,j) has h-degree at most 3j.
    max_degree = sum(3*j for _, j in powers)
    det_values = []
    for h in range(max_degree + 1):
        rows = []
        for shift in range(9):
            x, y = (1 + shift)**3, (1 + shift + h)**3
            rows.append([x**i * y**j for i, j in powers])
        det_values.append(determinant(rows))
    coefficients = integer_sample_polynomial(det_values)
    assert coefficients[:5] == [0] * 5
    assert coefficients[5] != 0
    divided_det = determinant([cubic_divided_row(1, 0, i) for i in range(9)])
    # The fixed change of basis on the nine monomials has determinant +/-2.
    assert abs(divided_det) == 2 * abs(coefficients[5])
    print(f"Nine cubic shifts: the raw determinant has zero of exact order 5; "
          f"its h^5 coefficient is {coefficients[5]}.")


def rational_function_example():
    """Diagonal minors for degree three with two finite complex poles."""
    rows = []
    for z in range(1, 10):
        x = z + Rational(1, 1 + z*z)
        derivative = 1 - Rational(2*z, (1 + z*z)**2)
        rows.append([1, x, x**2, x**3, x**4, derivative,
                     2*x*derivative, x*x*derivative, derivative**2])
    diagonal = Matrix(rows)
    assert diagonal[:8, :8].det() != 0
    assert diagonal.det() != 0
    print("Nonpolynomial cubic f(z)=z+1/(1+z^2): both diagonal minors nonzero.")


if __name__ == "__main__":
    quadratic_identities()
    eight_cubic_certificate()
    nine_cubic_obstruction()
    rational_function_example()

