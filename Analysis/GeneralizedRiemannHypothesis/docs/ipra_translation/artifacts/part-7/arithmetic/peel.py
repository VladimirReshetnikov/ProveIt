"""Audit a residual-degree proof using literal quotient searches and single cancellations."""
from functools import lru_cache
from math import isqrt

ZERO = ()
ONE = (1,)


def canonical(coefficients, p):
    a = [x % p for x in coefficients]
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def add(a, b, p):
    return canonical(((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
                      for i in range(max(len(a), len(b)))), p)


def scale(a, c, p):
    return canonical((c * x for x in a), p)


def shift(a, k):
    return (0,) * k + a if a else ZERO


@lru_cache(None)
def product(a, b, p):
    if not a or not b:
        return ZERO
    row = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            row[i+j] += x*y
    return canonical(row, p)


@lru_cache(None)
def monic(e, a, p):
    digits = []
    for _ in range(e):
        a, digit = divmod(a, p)
        digits.append(digit)
    assert a == 0
    return tuple(digits) + ONE


@lru_cache(None)
def quotient(target, factor, p):
    width = len(target) - len(factor)
    if width < 0:
        return None
    answer = None
    for b in range(p**width):
        value = monic(width, b, p)
        if product(factor, value, p) == target:
            answer = value
    return answer


@lru_cache(None)
def irreducible(g, p):
    return len(g) >= 2 and all(quotient(g, monic(e, a, p), p) is None
                               for e in range(1, len(g)-1) for a in range(p**e))


def dot(x, y, p):
    return add(product(x[0], y[0], p), product(x[1], y[1], p), p)


def bezout(g, h, p):
    """Record both directions at every individual leading-term cancellation."""
    rows = [g, h]
    forward = [[ONE, ZERO], [ZERO, ONE]]
    inverse = [[ONE, ZERO], [ZERO, ONE]]
    steps = 0
    m = max(len(g), len(h)) - 1
    while rows[0] and rows[1]:
        i = int(len(rows[0]) < len(rows[1]))
        j = 1 - i
        delta = len(rows[i]) - len(rows[j])
        diff = add(rows[i], scale(shift(rows[j], delta), -1, p), p)
        coefficient = diff[-1] if diff else 1
        inv = pow(coefficient, p-2, p)
        assert coefficient * inv % p == 1
        before = sum(map(len, rows))
        rows[i] = scale(diff, inv, p)
        assert sum(map(len, rows)) < before
        for k in range(2):
            forward[i][k] = scale(add(forward[i][k], scale(shift(forward[j][k], delta), -1, p), p), inv, p)
            inverse[k][j] = add(inverse[k][j], shift(inverse[k][i], delta), p)
            inverse[k][i] = scale(inverse[k][i], coefficient, p)
        steps += 1
        assert [dot(r, (g,h), p) for r in forward] == rows
        assert [dot(r, rows, p) for r in inverse] == [g,h]
        assert max(len(q) for mat in (forward, inverse) for r in mat for q in r) <= 1 + steps*m
    assert steps <= len(g)+len(h)
    i = int(not rows[0])
    assert rows[i] == ONE, (rows, g, h)
    return forward[i]


def scan(p, m, w, k):
    assert p >= 2 and all(p % n for n in range(2, isqrt(p)+1))
    F = monic(m, w, p)
    accepted = [g for e in range(1, m+1) if k % e == 0 for a in range(p**e)
                if irreducible(g := monic(e, a, p), p) and quotient(F, g, p) is not None]
    R = F
    cost = diamonds = 0
    for i, g in enumerate(accepted):
        Rnext = quotient(R, g, p)
        assert Rnext is not None
        for h in accepted[i+1:]:
            W = quotient(R, h, p)
            assert W is not None
            U,V = bezout(g, h, p)
            witness = add(product(U,W,p), product(V,Rnext,p), p)
            assert product(h,witness,p) == Rnext
            assert witness[-1] == 1 and len(witness) == len(Rnext)-len(h)+1
            diamonds += 1
        cost += len(g)-1
        R = Rnext
        assert cost + len(R)-1 == m
    return cost, len(R)-1, diamonds


def main():
    total = n_diamonds = 0
    for p, max_degree in [(2,5),(3,3),(5,2)]:
        for m in range(1, max_degree+1):
            for w in range(p**m):
                for k in [1,2,3,6]:
                    cost, residual, diamonds = scan(p,m,w,k)
                    assert cost + residual == m
                    total += 1
                    n_diamonds += diamonds
    for p,m,k in [(2,7,3),(2,8,6),(3,6,6),(5,4,2)]:
        _, _, diamonds = scan(p,m,p-1,k)
        total += 1
        n_diamonds += diamonds
    print(f"PASS {total} complete packet scans, {n_diamonds} local cancellation certificates.")
    print("Each certificate matched both transformation identities at every step.")


if __name__ == "__main__":
    main()
