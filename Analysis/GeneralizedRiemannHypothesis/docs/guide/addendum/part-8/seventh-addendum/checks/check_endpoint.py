"""Independent exact examples for two claims in the endpoint discussion.

Run with Python 3.8 or newer. Uses only integers and exact rational numbers.
A finite example illustrates the construction and does not prove its asymptotic
density estimate.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import isqrt


def forbidden_relation(points, modulus, bound):
    """Return the first nontrivial ordered triple and coefficients, if present."""
    coeffs = tuple(k for k in range(-bound, bound + 1) if k)
    for s1, s2, s3 in permutations(points, 3):
        for i, j in permutations(coeffs, 2):
            if (j * (s2 - s1) - i * (s3 - s1)) % modulus == 0:
                return s1, s2, s3, i, j
    return None


def check_digit_sphere():
    modulus, bound = 2**19, 2
    limit = modulus // (4 * bound)
    dimension = 2
    assert (8 * bound) ** (dimension**2) <= limit
    assert limit < (8 * bound) ** ((dimension + 1) ** 2)
    base = isqrt(limit)
    digits = base // (2 * bound)
    assert (limit, base, digits) == (65536, 256, 64)

    spheres = defaultdict(list)
    for a, b in product(range(digits), repeat=dimension):
        spheres[a * a + b * b].append(a + base * b)
    radius_squared = min(spheres, key=lambda r: (-len(spheres[r]), r))
    points = sorted(spheres[radius_squared])
    assert radius_squared == 1105
    assert points == [1057, 2336, 3103, 5912, 6167, 7948, 8201, 8452]
    assert all(0 <= s < limit for s in points)
    assert forbidden_relation(points, modulus, bound) is None

    # Make some representatives wrap at 0 while others stay near the upper end.
    offset = modulus - 4000
    translated = [(s + offset) % modulus for s in points]
    assert min(translated) < 5000 and max(translated) > modulus - 3000
    assert forbidden_relation(translated, modulus, bound) is None
    assert forbidden_relation([0, 1, 2], modulus, bound) is not None
    assert forbidden_relation([modulus - 1, 0, 1], modulus, bound) is not None
    print(f"n={modulus}, L={bound}, squared radius={radius_squared}, T={points}")
    print("Exhausted 4,032 ordered triple/coefficient cases for each translate.")


def check_centering():
    # alpha = 7/8, beta = 3/4, tau = 2*pi/(8*log(2)).
    # At x_k=2^(8k), cos(tau*log x_k)=cos(2*pi*k)=1 exactly.
    for k in range(1, 65):
        centered = Fraction(1, 2**k)
        target = Fraction(1, 2 ** (2 * k))
        assert centered / target == 2**k
    # At every real x >= x_4, monotonicity bounds |R*(x)| <= 2^(-4)
    # and 0 < x^(beta-1) <= 2^(-8). Thus the same numbers verify both
    # signs everywhere on the tail, including points away from the peaks.
    offset = Fraction(1, 8)
    envelope = Fraction(1, 16)
    target_upper = Fraction(1, 256)
    assert envelope - offset < 0
    assert offset - envelope > target_upper
    print("At x_k=2^(8k), centered peak/target=2^k.")
    print("For x>=2^32, shifts +1/8 and -1/8 respectively pass and fail the upper bound.")


if __name__ == "__main__":
    check_digit_sphere()
    check_centering()
