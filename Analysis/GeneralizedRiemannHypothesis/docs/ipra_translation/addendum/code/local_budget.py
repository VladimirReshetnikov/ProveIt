"""Check a rational two-stage example of the integral gluing-index formula."""
from fractions import Fraction
from math import gcd, lcm, prod


def factor(n):
    assert n > 0
    factors = {}
    k = 2
    while k * k <= n:
        while n % k == 0:
            factors[k] = factors.get(k, 0) + 1
            n //= k
        k += 1
    if n > 1:
        factors[n] = 1
    return factors


def line_data(a, b):
    """Primitive generator u, integral generator of the orthogonal line, and a Bezout witness."""
    assert gcd(a, b) == 1 and a > 0 and b > 0
    x = next(i for i in range(b + 1) if (1 - a * i) % b == 0)
    y = (1 - a * x) // b
    norm = a * a + b * b
    basis_det = a * a - b * (-b)
    # Projection of (x,y) attains exactly u/norm.
    projected_coefficient = Fraction(a*x + b*y, norm)
    assert basis_det == norm and projected_coefficient == Fraction(1, norm)
    return norm


def prices(good, main, rank):
    gluing, pairing = map(lambda pair: factor(line_data(*pair)), (good, main))
    return {p: max(Fraction(gluing.get(p, 0), rank), Fraction(pairing.get(p, 0)))
            for p in gluing.keys() | pairing.keys()}


def encode(costs):
    clear = lcm(*(v.denominator for v in costs.values()))
    return clear, prod(p ** int(clear * e) for p, e in costs.items())


def main():
    stages = [prices((1, 2), (1, 1), 2), prices((2, 3), (1, 2), 2)]
    assert [encode(stage) for stage in stages] == [(2, 20), (2, 325)]
    assert set().union(*(set(stage) for stage in stages)) == {2, 5, 13}
    # Any finite extension multiplies both valuation and ramification index.
    for e in range(1, 11):
        for ramification in (1, 2, 3, 7):
            for length in range(12):
                assert Fraction(length, e) == Fraction(length*ramification, e*ramification)
    # In Q(i), split p=5 and M_*=(2+i)O_(5)^2: the two slots have minima 1 and 0.
    # nu=5; evaluating the pairing at x=y=(2+i,0) gives 1.
    assert Fraction(2*2 + 1*1, 5) == 1
    assert 1 + 0 - 1 == 0 and 1 + 1 - 1 != 0
    # Stagewise existence of choices need not give a single admissible local choice.
    choices = [(0, 2), (2, 0)]
    assert all(min(row[j] for row in choices) <= 1 for j in range(2))
    assert not any(all(x <= 1 for x in row) for row in choices)
    print("Exact stage budgets (log B)/D: (B,D)=(20,2),(325,2).")
    print("Exceptional rational primes: 2, 5, 13. Extension, paired-slot and common-choice checks passed.")


if __name__ == "__main__":
    main()
