"""Exact first-power regression cases. Coefficients are in increasing order."""
from math import gcd, isqrt


def is_prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))


def degree_after_roots(coefficients, p):
    q = list(coefficients)
    removed = []
    for s in range(1, p):
        value = 0
        for u in reversed(coefficients):
            value = (u + s * value) % p
        if value:
            continue
        assert all((s - r) % p for r in removed)
        assert len(q) >= 2
        carry = q[-1]
        reversed_quotient = [carry]
        for u in reversed(q[1:-1]):
            carry = (u + s * carry) % p
            reversed_quotient.append(carry)
        assert (q[0] + s * carry) % p == 0
        q = reversed_quotient[::-1]
        removed.append(s)
        assert q[-1] == 1 and len(q) + len(removed) == len(coefficients)
    return len(q) - 1, tuple(removed)


def count_check(p, m):
    L, g = p - 1, gcd(p - 1, m)
    A = [p - 1] + [0] * (g - 1) + [1]
    J = [int(j % g == 0) for j in range(L - g + 1)]
    deg_a, roots = degree_after_roots(A, p)
    _, jroots = degree_after_roots(J, p)
    direct = tuple(r for r in range(1, p) if pow(r, m, p) == 1)
    assert direct == roots and deg_a == 0 and len(roots) == g
    assert set(range(1, p)).difference(roots).issubset(jroots)
    assert len(jroots) <= L - g


def word_check(p, m, a):
    d, w = 1, 0
    for _ in range(m - 1):
        d = (-a * d) % p
        w = w * p + d
    assert w < p ** (m - 1)
    tail = [(w // p**i) % p for i in range(m - 1)] + [1]
    product = [(a * tail[0]) % p]
    product.extend((a * tail[j] + tail[j - 1]) % p for j in range(1, m))
    product.append(1)
    assert (product == [p - 1] + [0] * (m - 1) + [1]) == (
        (a * d) % p == p - 1) == (pow(-a, m, p) == 1)


if __name__ == '__main__':
    primes = [p for p in range(2, 101) if is_prime(p)]
    for p in primes:
        for m in range(1, 49):
            count_check(p, m)
    word_cases = 0
    for p in range(2, 34):
        for m in range(1, 30):
            for a in range(p):
                word_check(p, m, a)
                word_cases += 1
    print(f'{48 * len(primes)} prime/degree counts and {word_cases} linear quotient words passed.')
