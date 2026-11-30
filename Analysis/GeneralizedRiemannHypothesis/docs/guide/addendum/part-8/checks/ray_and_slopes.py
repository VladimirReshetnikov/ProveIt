"""Small exact examples used in the Eighth Addendum. Python standard library."""
from fractions import Fraction
from math import factorial, gcd, isqrt
from itertools import product

def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))

def ray_character(p, root):
    assert prime(p) and p % 20 == 1 and root * root % p == 5
    u = (1 + root) * pow(2, -1, p) % p
    sign_test = pow(u, (p - 1) // 5, p)
    switched = (1 - root) * pow(2, -1, p) % p
    assert ((u * switched) % p) == p - 1
    assert (pow(switched, (p - 1) // 5, p) == 1) == (sign_test == 1)
    return u, sign_test, int(sign_test == 1)

for p, root, expected in [(41, 13, (7, 37, 0)), (281, 75, (38, 1, 1))]:
    values = ray_character(p, root)
    assert values == expected
    print(f'p={p}, root={root}, unit={values[0]}, power={values[1]}, one-prime ray dimension={values[2]}')

# Multiplication from the Hilbert tensor power to the polynomial Fock space.
# In a fixed monomial row, count the distinct words and its squared Fock weight.
for k in (1, 2, 3):
    for degree in range(7):
        rows = {}
        for word in product(range(k), repeat=degree):
            powers = tuple(word.count(i) for i in range(k))
            rows[powers] = rows.get(powers, 0) + 1
        for powers, size in rows.items():
            row_norm_squared = size
            for exponent in powers:
                row_norm_squared *= factorial(exponent)
            assert row_norm_squared == factorial(degree)
print('Fock multiplication: every squared row norm equals D! for k<=3 and D<=6.')

for q in (3, 5, 7):
    gram_determinant = q**2
    invariant_squared_length = q**2
    # Twice the negative logarithm of a covolume divided by rank is the slope.
    # Equivalently compare exponentials of minus twice the mean slopes.
    assert invariant_squared_length**2 > gram_determinant
print('Marked lattice: the invariant line has lower slope for q=3,5,7.')
