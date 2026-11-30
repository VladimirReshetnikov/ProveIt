"""Exact finite checks of the two J-route examples in geometry.tex."""
from itertools import product


def frobenius(p):
    """Signs of sqrt(-d), sqrt(-q), sqrt(2) for d=263, q=11."""
    return tuple(int(pow(a % p, (p - 1) // 2, p) != 1)
                 for a in (-263, -11, 2))


def check_cm_orbit(p, expected):
    zero = (0, 0, 0)
    c = (1, 1, 0)
    dec = {zero, frobenius(p)}
    conjugate = {tuple(a ^ b for a, b in zip(g, c)) for g in dec}
    assert dec.isdisjoint(conjugate)
    phi = {(0, a, b) for a, b in product((0, 1), repeat=2)}
    multiplicities = (len(dec & phi), len(conjugate & phi))
    assert multiplicities == expected
    print(f"p={p}, Frobenius={frobenius(p)}, counts in CM type={multiplicities}")


def main():
    assert 11 % 8 == 3 and 263 % 16 == 7 and 263 % 11 == 10
    assert all(x * x % 23 == a % 23 for x, a in [(5, 2), (9, -11), (6, -263)])
    check_cm_orbit(23, (1, 0))
    check_cm_orbit(47, (1, 1))
    # The affine 2-torsion is exactly y=0 as the characteristic is odd.
    roots = [x for x in range(7) if (x ** 3 - x) % 7 == 0]
    assert roots == [0, 1, 6] and len(roots) + 1 > 2
    print("E/F_7, degree two: affine x of 2-torsion =", roots,
          "and the identity is the fourth point")


if __name__ == "__main__":
    main()
