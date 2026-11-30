"""Independent small finite replay of witness search, quotient recurrence, and remainder."""
from collections import Counter
from itertools import product


def digit(word, index, p):
    return word // p**index % p


def coefficient(degree, word, index, p):
    if index < degree:
        return digit(word, index, p)
    return int(index == degree)


def convolution(e, a, h, b, j, p):
    return sum(coefficient(e, a, i, p) * coefficient(h, b, j-i, p) for i in range(j+1))


def packet_accepts(p, e, a, h, b, w):
    return all(convolution(e, a, h, b, j, p) % p == coefficient(e+h, w, j, p)
               for j in range(e+h+1))


def divide(p, e, a, h, w):
    z = 0
    for t in reversed(range(h)):
        provisional = p**(t+1)*z
        col = e+t
        partial = sum(coefficient(e, a, i, p) * coefficient(h, provisional, col-i, p)
                      for i in range(e))
        diff = (coefficient(e+h, w, col, p) - partial) % p
        z = p*z + diff
    residual = sum(((coefficient(e+h, w, j, p)-convolution(e, a, h, z, j, p)) % p)*p**j
                   for j in range(e))
    return z, residual


def verify(p, e, a, h, w):
    b, r = divide(p, e, a, h, w)
    assert b < p**h and r < p**e
    for j in range(e+h+1):
        actual = (convolution(e, a, h, b, j, p) + digit(r, j, p)) % p
        assert actual == coefficient(e+h, w, j, p)
    found = [u for u in range(p**h) if packet_accepts(p, e, a, h, u, w)]
    assert found == ([b] if r == 0 else [])
    return r == 0


def main():
    totals = Counter()
    for p, limit in [(2, 5), (3, 4), (4, 3), (6, 2), (8, 2)]:
        for d in range(limit+1):
            for e in range(d+1):
                for a, w in product(range(p**e), range(p**d)):
                    totals[p, verify(p, e, a, d-e, w)] += 1
        print(f"base {p}: {totals[p,True]} accepted; {totals[p,False]} rejected")
    for p in [2, 3, 4, 6, 8]:
        # The product program ignores digits that lie above the stipulated degrees.
        verify(p, 2, p**4+1, 2, p**6+3)
    print(f"{sum(totals.values())} canonical examples and 5 padded examples passed.")
    for w in (7, 8, 9):
        print(f"p=8, divisor X+1, dividend X²+word({w}): quotient word, remainder =", divide(8,1,1,1,w))


if __name__ == '__main__':
    main()
