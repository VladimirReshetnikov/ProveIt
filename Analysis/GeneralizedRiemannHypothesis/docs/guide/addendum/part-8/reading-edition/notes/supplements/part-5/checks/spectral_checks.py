"""Exact finite checks for the trace and filtered-energy examples.

Run with python3 spectral_checks.py. Only the standard library is needed.
"""
from fractions import Fraction
from itertools import product


def dot(left, right, p):
    return sum(a * b for a, b in zip(left, right)) % p


def check_line_incidence(p, r):
    vectors = tuple(product(range(p), repeat=r))
    line_value = 11

    def weight(z):
        if not any(z[1:]):
            return line_value
        return 1 + sum((i + 2) * x**2 for i, x in enumerate(z))

    actual = sum(weight(z) for eta in vectors if eta[0] == 1
                 for z in vectors if dot(eta, z, p) == 1)
    expected = p**(r - 2) * (line_value + sum(weight(z) for z in vectors if any(z)))
    assert actual == expected


def check_positive_moments():
    # d=1, c=3, T = [[0,2],[1,0]]; TT* = diag(4,1).
    # Both eigenvalues have |z|^2=2, so their logarithmic weights are 1/2.
    # p(X)=X^2/4 is 1/2 at both eigenvalues, while p(T) != e.
    t_squared_diagonal = (2, 2)
    projection_diagonal = (1, 0)
    polynomial_diagonal = tuple(Fraction(e, 4) for e in t_squared_diagonal)
    assert polynomial_diagonal != projection_diagonal
    assert sum(polynomial_diagonal) == sum(projection_diagonal)


def check_flag_weights():
    # Basis ordered by decreasing threshold, m=3, K=4.
    z_values = [4, 2, -3]
    gammas = [5, 1, 0]
    amplitudes = [[1, 2, -1], [3, 1, 2], [2, -1, 4]]
    mean, cutoff = 3, 4

    def clipped(s):
        return min(cutoff, max(0, mean - s))

    explicit = sum(amplitudes[j][i]**2 * max(0, clipped(g) - clipped(z))
                   for j, g in enumerate(gammas) for i, z in enumerate(z_values))
    breakpoints = sorted({0, cutoff, *(clipped(s) for s in gammas + z_values)})
    integrated = Fraction(0)
    for a, b in zip(breakpoints, breakpoints[1:]):
        threshold = mean - Fraction(a + b, 2)
        energy = sum(amplitudes[j][i]**2 for j, g in enumerate(gammas) if g < threshold
                     for i, z in enumerate(z_values) if z >= threshold)
        integrated += (b - a) * energy
    assert explicit == integrated


def check_scalar_normalization():
    delta = Fraction(1, 3)
    xi = 1 / (1 + delta**2)
    residual = (1 - xi * (1 + delta))**2 + (1 - xi * (1 - delta))**2
    assert residual == 2 * delta**2 / (1 + delta**2)
    assert residual / 2 == Fraction(1, 10)


def check_ray_residues():
    # All four primes of Q(i,sqrt(5)) over 41 are degree one.
    roots_i = [j for j in range(41) if j**2 % 41 == 40]
    roots_five = [j for j in range(41) if j**2 % 41 == 5]
    assert roots_i == [9, 32] and roots_five == [13, 28]
    residues = [((1 + j) * pow(2, -1, 41)) % 41 for j in roots_five]
    fifth_power_tests = [pow(a, 8, 41) for a in residues]
    assert fifth_power_tests[0] == 37
    assert (fifth_power_tests[0] * fifth_power_tests[1]) % 41 == 1


if __name__ == "__main__":
    for p in (2, 3, 5):
        for r in (2, 3):
            check_line_incidence(p, r)
    check_positive_moments()
    check_flag_weights()
    check_scalar_normalization()
    check_ray_residues()
    print("Verified line incidences, trace recovery, weighted flags, scalar normalization and ray residues.")
