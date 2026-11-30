"""Exhaustive finite replay of the canonical quotient-ring inverse search."""
from itertools import product


def trim(row):
    row = list(row)
    while row and row[-1] == 0:
        row.pop()
    return tuple(row)


def digits(word, p, length):
    coeff = []
    for _ in range(length):
        word, r = divmod(word, p)
        coeff.append(r)
    return trim(coeff)


def add(a, b, p, sign=1):
    n = max(len(a), len(b))
    return trim(((a[i] if i < len(a) else 0) + sign * (b[i] if i < len(b) else 0)) % p for i in range(n))


def mul(a, b, p):
    if not a or not b:
        return ()
    row = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            row[i + j] += u * v
    return trim(c % p for c in row)


def divrem(a, h, p):
    assert h and h[-1] == 1
    r = list(a)
    q = [0] * max(0, 1 + len(a) - len(h))
    for at in reversed(range(len(q))):
        c = r[at + len(h) - 1] % p
        q[at] = c
        for i, u in enumerate(h):
            r[at + i] = (r[at + i] - c * u) % p
    return trim(q), trim(r)


def monics(p, degree):
    for word in range(p**degree):
        coeff = digits(word, p, degree)
        yield coeff + (0,) * (degree - len(coeff)) + (1,)


def irreducibles(p, bound):
    factors = []
    for d in range(1, bound + 1):
        for h in monics(p, d):
            if all(divrem(h, f, p)[1] for f in factors if 2 * (len(f) - 1) <= d):
                factors.append(h)
    return factors


def inverse(g, h, p):
    e = len(h) - 1
    for n in range(p**e):
        u = digits(n, p, e)
        product = mul(u, g, p)
        if divrem(product, h, p)[1] == (1,):
            v, r = divrem(add((1,), product, p, sign=-1), h, p)
            assert not r and len(v) <= len(g) - 1
            assert add(product, mul(v, h, p), p) == (1,)
            return n, u, v
    raise ValueError("No inverse")


def main():
    n_pairs = 0
    for p, d in ((2, 4), (3, 3), (5, 2)):
        factors = irreducibles(p, d)
        largest = 0
        for g, h in product(factors, repeat=2):
            if g == h:
                continue
            n, u, v = inverse(g, h, p)
            assert len(u) <= len(h) - 1 and len(v) <= len(g) - 1
            largest = max(largest, n)
            n_pairs += 1
        print(f"p={p}, degrees 1..{d}, irreducibles={len(factors)}, ordered pairs={len(factors)*(len(factors)-1)}, largest first successful word={largest}")
    print(f"PASS: {n_pairs} bounded inverse searches; both Bezout degrees and identities verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    main()
