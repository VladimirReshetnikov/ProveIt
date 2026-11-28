#!/usr/bin/env python3
"""Exact checks supporting the direct-truncation growth proposal.

The universal analytic argument is in the accompanying mathematical report.
These checks exercise finite Abel identities (including the terminal boundary),
principal and nonprincipal periodic coefficients, and exact scalar certificates.
Only Python's standard library is required.
"""
from fractions import Fraction as Q
from itertools import product


def coeff(period, n):
    return Q(period[n % len(period)])


def partial(period, n):
    return sum((coeff(period, k) for k in range(1, n + 1)), Q(0))


def mean(period):
    return sum(map(Q, period), Q(0)) / len(period)


def power_integral(m, p):
    """Exact integral of t**(-p) from m to m+1, for p>=2."""
    assert p >= 2 and m >= 1
    return (Q(1, m ** (p - 1)) - Q(1, (m + 1) ** (p - 1))) / (p - 1)


def shifted_remainder(period, X, t):
    floor_t = t.numerator // t.denominator
    return partial(period, floor_t) - partial(period, X) - mean(period) * (t - X)


def finite_tail_integral(period, X, Y, s):
    kappa = mean(period)
    A_X = partial(period, X)
    out = Q(0)
    for m in range(X, Y):
        c = partial(period, m) - A_X + kappa * X
        out += c * power_integral(m, s + 1) - kappa * power_integral(m, s)
    return out


def check_finite_abel(period, X, Y, s):
    left = sum((coeff(period, n) / n ** s for n in range(X + 1, Y + 1)), Q(0))
    kappa = mean(period)
    boundary = shifted_remainder(period, X, Q(Y)) / Y ** s
    right = kappa * (Q(1, X ** (s - 1)) - Q(1, Y ** (s - 1))) / (s - 1)
    right += boundary + s * finite_tail_integral(period, X, Y, s)
    assert left == right, (period, X, Y, s, left, right)
    # Independently check the unshifted-remainder version used by the source.
    unshifted_integral = Q(0)
    for m in range(X, Y):
        unshifted_integral += partial(period, m) * power_integral(m, s + 1)
        unshifted_integral -= kappa * power_integral(m, s)
    r_X = partial(period, X) - kappa * X
    r_Y = partial(period, Y) - kappa * Y
    unshifted_right = kappa * (Q(1, X ** (s - 1)) - Q(1, Y ** (s - 1))) / (s - 1)
    unshifted_right += r_Y / Y**s - r_X / X**s + s * unshifted_integral
    assert left == unshifted_right, (period, X, Y, s, left, unshifted_right)
    return boundary != 0


def main():
    # Real and imaginary parts of complex coefficients can be tested independently,
    # because the Abel identity is complex-linear.
    periods = {
        'principal_mod_1': (1,),
        'principal_mod_4': (0, 1, 0, 1),
        'principal_mod_6': (0, 1, 0, 0, 0, 1),
        'quadratic_mod_3': (0, 1, -1),
        'odd_mod_4': (0, 1, 0, -1),
        'order_4_mod_5_real': (0, 1, 0, 0, -1),
        'order_4_mod_5_imag': (0, 0, 1, -1, 0),
        'generic_periodic': (Q(1, 2), -1, Q(1, 3), Q(2, 3)),
    }
    finite_checks = boundary_checks = remainder_checks = scalar_checks = 0
    for name, period in periods.items():
        N = len(period)
        for X, gap, s in product((1, 2, 5, 11), (1, 2, 7, 19), (2, 3, 4)):
            boundary_checks += check_finite_abel(period, X, X + gap, s)
            finite_checks += 1
        for X, t in product((1, 2, 5, 11), (Q(j, 3) for j in range(34, 100))):
            if t < X:
                continue
            assert abs(shifted_remainder(period, X, t)) <= 4 * N
            remainder_checks += 1
    for l in (Q(10), Q(101, 10), Q(11), Q(50), Q(100), Q(10**10)):
        value_difference = 50*l - 9*(2*l + 27)
        assert value_difference == 32*(l - 10) + 77 >= 0
        derivative_difference = 100*l*l - 9*(4*l*l + 62*l + 64)
        assert derivative_difference == 64*(l - 10)**2 + 722*(l - 10) + 244 >= 0
        assert 40*l - 9*(2*l + 17) == 22*(l - 10) + 67 >= 0
        assert 80*l*l - 9*(4*l*l + 42*l + 44) == 44*(l - 10)**2 + 502*(l - 10) + 224 >= 0
        scalar_checks += 4
    assert boundary_checks > 0, 'tests must exercise a nonzero finite boundary'
    print(f'PASS: {finite_checks} exact finite Abel identities in each of TWO forms')
    print(f'PASS: {boundary_checks} identities have nonzero terminal boundary')
    print(f'PASS: {remainder_checks} bounded-remainder sample checks')
    print(f'PASS: {scalar_checks} exact scalar-certificate instances')
    print('The polynomial certificates and analytic estimates are proved in the report;')
    print('these finite checks are not a Lean kernel verification.')


if __name__ == '__main__':
    main()
