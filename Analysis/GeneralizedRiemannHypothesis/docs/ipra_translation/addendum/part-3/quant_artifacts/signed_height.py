"""Exact finite examples for signed height, CM attainment, and common selectors.

Run with Python 3.8 or newer. Prices are represented by rational numbers R
and integers d with price log(R)/d, so comparisons use only integer powers.
"""
from fractions import Fraction
from itertools import product
from math import factorial, gcd


def lcm(a, b):
    return a // gcd(a, b) * b


def price(places, weights, row, degree):
    """Each place records p, e, f and a tuple of valuations for each row."""
    powers = {}
    for place, probs in zip(places, weights):
        p, ram, residue, rows = place
        assert sum(probs) == 1 and all(v >= 0 for v in probs)
        assert len(rows[row]) == len(probs)
        mean = sum(b * v for b, v in zip(probs, rows[row]))
        powers[p] = powers.get(p, 0) - Fraction(residue, degree) * mean
    denominator = 1
    for power in powers.values():
        denominator = lcm(denominator, power.denominator)
    rat = Fraction(1)
    for p, power in powers.items():
        rat *= Fraction(p) ** int(power * denominator)
    return rat, denominator


def boundary(places, ideal_exponents, conj):
    """Check whether all normalized exponents of I*conj(I) agree over p."""
    totals = {}
    for i, ((p, e, f, _), v) in enumerate(zip(places, ideal_exponents)):
        j = conj[i]
        assert conj[j] == i and places[j][:3] == (p, e, f)
        k = Fraction(v + ideal_exponents[j], e)
        if p in totals and totals[p] != k:
            return False
        totals[p] = k
    return True


def multiply(a, b):
    # Coordinates in 1, pi for pi^2 = pi - 2.
    x, y = a
    z, w = b
    return x * z - 2 * y * w, x * w + y * z + y * w


def conjugate(a):
    x, y = a
    return x + y, -y


def norm(a):
    n, zero = multiply(a, conjugate(a))
    assert zero == 0
    return n


def val_pi(a):
    assert a != (0, 0)
    x, y = a
    result = 0
    while x % 2 == 0:
        # If x + y*pi = pi*(c+d*pi), then x=-2d and y=c+d.
        d = -x // 2
        x, y = y - d, d
        result += 1
    return result


def example_selectors():
    places = [(2, 1, 1, [(-2, 0), (0, -2)])]
    options = [[(1, 0)], [(0, 1)], [(Fraction(1, 2), Fraction(1, 2))]]
    prices = [[price(places, w, row, 1) for row in range(2)] for w in options]
    assert prices == [[(4, 1), (1, 1)], [(1, 1), (4, 1)], [(2, 1), (2, 1)]]

    pi = (0, 1)
    bar = conjugate(pi)
    assert multiply(pi, bar) == (2, 0)
    assert pi[0] + bar[0] == 1 and pi[1] + bar[1] == 0
    H = [multiply(pi, pi), multiply(bar, bar)]
    assert [norm(h) for h in H] == [4, 4]
    for row, multiplier in enumerate(H):
        at_places = val_pi(multiplier), val_pi(conjugate(multiplier))
        assert at_places == ((2, 0), (0, 2))[row]
        for local_place, mult_val in enumerate(at_places):
            demand = places[0][3][row][local_place]
            assert mult_val + demand == 0
    print("Two rows: deterministic costs (log 4, 0) or (0, log 4); split costs (log 2, log 2).")


def example_boundary():
    roots = [a for a in range(17) if (a**4 + 1) % 17 == 0]
    assert roots == [2, 8, 9, 15]  # The roots of Phi_8; conjugation inverts them.
    conj = [roots.index(pow(x, -1, 17)) for x in roots]
    places = [(17, 1, 1, None)] * len(roots)
    assert not boundary(places, [1, 0, 0, 0], conj)
    # A simple independent test: exact attainment iff pair-sums are equal.
    for v in product(range(-2, 3), repeat=4):
        sums = {v[i] + v[conj[i]] for i in range(4)}
        assert boundary(places, v, conj) == (len(sums) == 1)
    print("CM boundary: 625 signed ideal patterns checked at the four places over 17.")


def val(n, p):
    assert n
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


def crt(left, lm, right, rm):
    assert gcd(lm, rm) == 1
    return (left + (right - left) * pow(lm, -1, rm) % rm * lm) % (lm * rm)


def splitting_poly(L, primes, aux):
    """Over Q, and over K when the auxiliary prime is unramified in it."""
    base = [1]  # Low-to-high coefficient order, product of X-i.
    for i in range(1, L + 1):
        result = [0] * (len(base) + 1)
        for j, coeff in enumerate(base):
            result[j] -= i * coeff
            result[j + 1] += coeff
        base = result
    moduli = {p: 2 * val(factorial(L - 1), p) + 1 for p in primes}
    modulus = 1
    for p, k in moduli.items():
        modulus *= p**k
    coeffs = [crt(c, modulus, aux if j == 0 else 0, aux**2)
              for j, c in enumerate(base[:-1])]
    return coeffs + [1], moduli


def eval_at(coeffs, x):
    n = 0
    for a in reversed(coeffs):
        n = n * x + a
    return n


def check_splitting():
    count = 0
    for L in range(2, 9):
        F, ks = splitting_poly(L, (2, 3, 5), 7)
        D = [i * c for i, c in enumerate(F) if i]
        assert all(not c % 7 for c in F[:-1]) and F[0] % 49 == 7
        for p, k in ks.items():
            boxes = []
            for x in range(1, L + 1):
                a = val(eval_at(D, x), p)
                assert a == val(factorial(x - 1) * factorial(L - x), p)
                assert eval_at(F, x) % (p**k) == 0 and 2 * a < k
                # Lift a root four extra digits, preserving its isolating ball.
                root = x
                for precision in range(k, k + 4):
                    m = p ** (precision - a)
                    candidates = [root + t * m for t in range(p)]
                    passing = [r for r in candidates if eval_at(F, r) % (p ** (precision + 1)) == 0]
                    assert len(passing) == 1
                    root = passing[0]
                for center, depth in boxes:
                    assert (root - center) % (p ** min(k - a, depth))
                boxes.append((x, k - a))
                count += 1
    print(f"Finite splitting: {count} disjoint Hensel branches certified over 2, 3 and 5.")


if __name__ == "__main__":
    example_selectors()
    example_boundary()
    check_splitting()
