"""Certify the two numerical uses of AF-F16 using exact rational intervals."""
from dataclasses import dataclass
from fractions import Fraction as F


@dataclass(frozen=True)
class Interval:
    lo: F
    hi: F

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __mul__(self, other):
        ends = [a * b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(ends), max(ends))

    def __truediv__(self, other):
        assert other.lo > 0
        return self * Interval(1 / other.hi, 1 / other.lo)


def point(value):
    return Interval(F(value), F(value))


def log_unit(x):
    """Enclose log(x) for rational 1 <= x <= 2 by the atanh series."""
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    count = 18
    partial = 2 * sum(z ** (2 * i + 1) / (2 * i + 1) for i in range(count))
    tail = 2 * z ** (2 * count + 1) / ((2 * count + 1) * (1 - z * z))
    return Interval(partial, partial + tail)


def log(value):
    x, k = F(value), 0
    assert x > 0
    while x < 1:
        x *= 2
        k -= 1
    while x > 2:
        x /= 2
        k += 1
    return log_unit(x) + point(k) * log_unit(F(2))


def entropy(x):
    return -(point(x) * log(x) + point(1 - x) * log(1 - x))


def check(c, theta, a, saving, query, epsilon):
    gamma = point(theta) * log(F(c - 1, 9)) / log(4)
    q = (entropy(theta) + point(theta) * log(9)) / log(4)
    denominator = (point(c) * log(10) + -point(F(c, 2)) * entropy(F(1, c))
                   + -point(c - 1) * log(3) + gamma * log(4))
    width_range = log(4) / denominator
    assert a / 40 < epsilon < width_range.lo
    assert a - 2 > saving
    assert a * gamma.lo > saving
    assert a * q.hi < query
    print(f"c={c}, theta={theta}, width exponent={a}, "
          f"certified saving={saving}, query exponent={query}")


if __name__ == "__main__":
    check(23, F(1, 22), F("2.061"), F(".06"), F(".424"), F(".0517"))
    check(22, F(5, 48), F("2.1335"), F(2, 15), F(13, 15), F(".054"))
