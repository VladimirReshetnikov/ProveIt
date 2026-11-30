"""Verify split-polynomial certificates on a disk using Gaussian rational arithmetic.

Two examples use proposed dyadic roots for X^2+2 and X^3-2. All acceptance
decisions use exact arithmetic. A failed perturbation provides a negative control.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import isqrt

Rational = Fraction


@dataclass(frozen=True)
class Gaussian:
    real: Rational = Rational(0)
    imag: Rational = Rational(0)

    def __add__(self, other):
        return Gaussian(self.real + other.real, self.imag + other.imag)

    def __sub__(self, other):
        return Gaussian(self.real - other.real, self.imag - other.imag)

    def __mul__(self, other):
        return Gaussian(self.real * other.real - self.imag * other.imag,
                        self.real * other.imag + self.imag * other.real)

    def bound(self):
        return abs(self.real) + abs(self.imag)


def synthetic_division(coeffs, root):
    """Descending coefficient order. Return the quotient and the remainder."""
    quotient = [coeffs[0]]
    for coefficient in coeffs[1:-1]:
        quotient.append(quotient[-1] * root + coefficient)
    return quotient, quotient[-1] * root + coeffs[-1]


def split_error(monic_coeffs, roots, disk_radius):
    """Bound sup |P-product| + sup |P'-product'| on the prescribed disk."""
    current = list(monic_coeffs)
    assert current[0] == Gaussian(1) and len(roots) == len(current) - 1
    accumulated_error = Rational(0)
    product_bound = Rational(1)
    for root in roots:
        current, remainder = synthetic_division(current, root)
        accumulated_error += product_bound * remainder.bound()
        product_bound *= 1 + disk_radius + root.bound()
    assert current == [Gaussian(1)]
    return accumulated_error


def cube_floor(x):
    low, high = 0, 1
    while high**3 <= x:
        high *= 2
    while high - low > 1:
        center = (low + high) // 2
        if center**3 <= x:
            low = center
        else:
            high = center
    return low


def main():
    scale = 2**40
    root2 = Rational(isqrt(2 * scale**2), scale)
    root3 = Rational(isqrt(3 * scale**2), scale)
    cube2 = Rational(cube_floor(2 * scale**3), scale)
    tests = [
        ("X^2+2", [Gaussian(1), Gaussian(), Gaussian(2)],
         [Gaussian(0, root2), Gaussian(0, -root2)]),
        ("X^3-2", [Gaussian(1), Gaussian(), Gaussian(), Gaussian(-2)],
         [Gaussian(cube2), Gaussian(-cube2 / 2, cube2 * root3 / 2),
          Gaussian(-cube2 / 2, -cube2 * root3 / 2)]),
    ]
    for name, coeffs, roots in tests:
        bound = split_error(coeffs, roots, 5)
        assert 0 < bound < Rational(1, 2**30)
        perturbed = [roots[0] + Gaussian(Rational(1, 32)), *roots[1:]]
        assert split_error(coeffs, perturbed, 5) > Rational(1, 2**30)
        print(f"{name}: split approximation on |s| <= 5 passes 2^-30;"
              " negative control rejected.")


if __name__ == "__main__":
    main()
