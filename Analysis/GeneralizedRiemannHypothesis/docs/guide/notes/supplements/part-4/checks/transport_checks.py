"""Exact regression examples for J9/J10. Python 3, standard library only."""
from fractions import Fraction
from itertools import product


def valuation(value, prime):
    if value == 0:
        return float('inf')
    numerator, denominator = value.as_integer_ratio()
    power = 0
    while numerator % prime == 0:
        numerator //= prime
        power += 1
    while denominator % prime == 0:
        denominator //= prime
        power -= 1
    return power


def inverse_product(roots, degree):
    coeff = [Fraction(1)] + [Fraction(0)] * degree
    for root in roots:
        for i in range(1, degree + 1):
            coeff[i] -= root * coeff[i - 1]
    return coeff


def price_example():
    prime, rank, inc, top_type = 3, 4, 3, 2
    target = rank + inc + 1
    base = [9, 3, 1, -2]
    even, odd = 4, 6
    roots = [Fraction(prime) ** (even - odd + inc - 2 * t) for t in range(inc + 1)]
    inv = inverse_product(roots, top_type)
    norms = [sum(base[:i]) + i * odd for i in range(top_type + 1)]
    prices = []
    for i in range(top_type + 1):
        scale = norms[top_type] - norms[i] + top_type * (target - top_type) - i * (target - i)
        coeff = inv[top_type - i] * Fraction(prime) ** scale
        prices.append(valuation(coeff, prime))
    assert prices == [26, 9, 0]
    return prices


def check_shapes():
    count = 0
    for k, step, j in product((2, 4, 6), (2, 4, 6), (1, 2, 3, 4)):
        base = [20 - 3 * i for i in range(k)]
        nodes = [50 + 24 * t for t in range(j)]
        shifts = [(k + (2 * (t + 1) - 1) * step) // 2 for t in range(j)]
        corrected = [b - h for b, h in zip(nodes, shifts)]
        old_weight = base + [-b for b in nodes[:-1] for _ in range(step)]
        new_weight = base + [-b for b in corrected[:-1] for _ in range(step)]
        old = [row + nodes[-1] for row in old_weight]
        new = [row + corrected[-1] for row in new_weight]
        assert all(a >= b >= 0 for a, b in zip(old, new))
        r, s = k + (j - 1) * step, k + j * step
        assert sum(old) - sum(new) == r * s // 2
        for top in (False, True):
            index = int(top)
            assert old[index] - new[index] == shifts[-1]
        assert old[0] - old[1] == new[0] - new[1]
        count += 1
    return count


if __name__ == '__main__':
    print('Transported coefficient valuations at 3:', price_example())
    print('Nested diagrams and column/height identities:', check_shapes(), 'examples')
