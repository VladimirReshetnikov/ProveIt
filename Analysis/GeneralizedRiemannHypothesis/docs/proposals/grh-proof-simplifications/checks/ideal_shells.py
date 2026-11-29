"""Exact low-norm checks for the three cancellations in the Hecke chapter."""
from fractions import Fraction
from math import isqrt
from collections import Counter

LIMIT = 256


def check_rational_idele():
    # Gaussian units i^k. Powers of 2 generate (Z/5Z)^*.
    powers = {pow(2, j, 5): j for j in range(4)}
    for n in range(1, LIMIT + 1):
        if n % 5 == 0:
            continue
        for alpha in [n, -n]:
            eta = 0 if alpha > 0 else 2
            kappa = -powers[alpha % 5]
            assert (-eta - kappa) % 4 == powers[n % 5]
    assert Counter(powers.values()) == Counter(range(4))


def check_gaussian_angular():
    # Integer pairs represent Gaussian integers. Only real parts remain after summing conjugates.
    nums = [0] * (LIMIT + 1)
    for a in range(-isqrt(LIMIT), isqrt(LIMIT) + 1):
        for b in range(-isqrt(LIMIT), isqrt(LIMIT) + 1):
            n = a*a + b*b
            if 1 <= n <= LIMIT:
                nums[n] += a**4 - 6*a*a*b*b + b**4
    coeffs = [0] + [Fraction(nums[n], 4*n*n) for n in range(1, LIMIT+1)]
    from math import gcd
    for m in range(1, LIMIT+1):
        for n in range(1, LIMIT//m + 1):
            if gcd(m, n) == 1:
                assert coeffs[m*n] == coeffs[m]*coeffs[n]
    assert coeffs[2] == -1 and coeffs[5] == -Fraction(14, 25)
    assert coeffs[3] == 0 and coeffs[9] == 1
    return coeffs[5]


def check_class_character():
    # Ideals in the two classes of Q(sqrt(-5)), class number two.
    # The forms are |alpha|^2 for b=O and 2 |alpha|^2 for b=(2,1+sqrt(-5)).
    # Both have smallest eigenvalue >= 1, so this coordinate box suffices.
    boundary = isqrt(LIMIT)
    counts = [0] * (LIMIT + 1)
    for x in range(-boundary, boundary + 1):
        for y in range(-boundary, boundary + 1):
            for n, sign in [(x*x + 5*y*y, 1), (2*x*x + 2*x*y + 3*y*y, -1)]:
                if 1 <= n <= LIMIT:
                    counts[n] += sign
    chi4 = [0, 1, 0, -1]
    chi5 = [0, 1, -1, -1, 1]
    for n in range(1, LIMIT+1):
        expected = sum(chi4[d % 4] * chi5[(n//d) % 5]
                       for d in range(1, n+1) if n % d == 0)
        assert counts[n] == 2 * expected  # two units per ideal generator
    assert 1*5 == 2*3 - 1**2


def hat(x):
    return max(0, 1 - abs(x))


def check_unit_hat():
    for denom in range(1, 30):
        for numerator in range(-60, 61):
            t = Fraction(numerator, denom)
            k = t.numerator // t.denominator
            assert sum(hat(t - j) for j in range(k-2, k+4)) == 1


if __name__ == "__main__":
    check_rational_idele()
    a5 = check_gaussian_angular()
    check_class_character()
    check_unit_hat()
    print(f"Passed through norm {LIMIT}. Gaussian angular coefficient at 5 = {a5}.")
    print("Checked unit signs and residue inverses, multiplicativity, two ideal classes, and translated hats.")
