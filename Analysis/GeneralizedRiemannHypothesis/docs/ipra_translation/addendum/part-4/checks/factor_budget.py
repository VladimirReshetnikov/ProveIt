"""Exercise the literal monic word scans and their degree budget on small fields."""
from functools import lru_cache
from math import gcd


def monic(p, degree, word):
    coefficients = []
    for _ in range(degree):
        word, digit = divmod(word, p)
        coefficients.append(digit)
    return (*coefficients, 1)


def mul(p, left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i+j] = (result[i+j] + a*b) % p
    return tuple(result)


@lru_cache(None)
def divides(p, e, a, target):
    h = len(target) - 1 - e
    return h >= 0 and any(mul(p, monic(p, e, a), monic(p, h, b)) == target
                          for b in range(p**h))


@lru_cache(None)
def irreducible(p, e, a):
    poly = monic(p, e, a)
    return e >= 1 and all(not divides(p, t, b, poly)
                          for t in range(1, e) for b in range(p**t))


def check_all_layers(p, m):
    target = monic(p, m, p - 1)
    accepted = [(e, a) for e in range(1, m+1) for a in range(p**e)
                if irreducible(p, e, a) and divides(p, e, a, target)]
    for k in range(1, 8):
        product, residual, total = (1,), target, 0
        for e, a in accepted:
            if k % e:
                continue
            f = monic(p, e, a)
            h = len(residual) - 1 - e
            assert h >= 0
            candidates = (monic(p, h, b) for b in range(p**h))
            quotients = [q for q in candidates if mul(p, f, q) == residual]
            assert len(quotients) == 1
            residual, = quotients
            product = mul(p, product, f)
            total += e
            assert mul(p, product, residual) == target
            assert total + len(residual) - 1 == m
        assert total <= m and total == gcd(m, p**k - 1)


if __name__ == '__main__':
    cases = [(p, m) for p, cutoff in ((2, 6), (3, 4), (5, 3))
             for m in range(1, cutoff + 1)]
    for p, m in cases:
        check_all_layers(p, m)
    print(f'{7 * len(cases)} literal irreducible degree scans passed for k = 1 through 7.')
