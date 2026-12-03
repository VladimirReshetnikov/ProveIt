"""Dynamic Poisson–binomial mass and cumulative probabilities over a prime field.

Each update changes one independent Bernoulli success probability. Fractions with
denominator invertible mod p are accepted. The output is the exact field residue
of a probability. Run this module for tests and a worked rational example.
"""

from fractions import Fraction
from random import Random

from any_order import EpochIndex


def _field_value(probability, p):
    if isinstance(probability, Fraction):
        return probability.numerator * pow(probability.denominator, -1, p) % p
    if isinstance(probability, int):
        return probability % p
    raise TypeError("supply an integer field element or an exact Fraction")


def _root(probability, p):
    # For probability zero the extra x factor is removed by shifting the requested order.
    return (1 - pow(probability, -1, p)) % p if probability else 0


class ReliabilityIndex:
    """Maintain the law of the total number of successes in independent trials."""

    def __init__(self, probabilities, stride: int, epoch_size: int, prime: int):
        self._p = prime
        self._probabilities = [_field_value(value, prime) for value in probabilities]
        self._zero_count = self._probabilities.count(0)
        self._scale = 1
        for value in self._probabilities:
            self._scale = self._scale * (value or 1) % prime
        roots = [_root(value, prime) for value in self._probabilities]
        self._index = EpochIndex(roots, stride, epoch_size, prime)

    def replace(self, position: int, probability) -> None:
        if not isinstance(position, int) or not 0 <= position < len(self._probabilities):
            raise IndexError("trial position out of range")
        p = self._p
        new = _field_value(probability, p)
        old = self._probabilities[position]
        self._index.replace(position, _root(new, p))
        self._scale = self._scale * (new or 1) * pow(old or 1, -1, p) % p
        self._zero_count += (new == 0) - (old == 0)
        self._probabilities[position] = new

    def pmf(self, k: int) -> int:
        """Probability that the total equals k."""
        if k < 0 or k > len(self._probabilities) - self._zero_count:
            return 0
        return self._scale * self._index.coefficient(k + self._zero_count) % self._p

    def cdf(self, k: int) -> int:
        """Probability that the total is at most k."""
        if k < 0:
            return 0
        if k >= len(self._probabilities) - self._zero_count:
            return 1
        return self._scale * self._index.prefix_sum(k + self._zero_count) % self._p

    def interval(self, low: int, high: int) -> int:
        """Probability that the total belongs to the inclusive interval [low, high]."""
        return (self.cdf(high) - self.cdf(low - 1)) % self._p if low <= high else 0


def _direct(probabilities):
    # Independent dynamic program by conditioning on the last trial. This also works over Q.
    distribution = [1]
    for value in probabilities:
        next_distribution = [0] * (len(distribution) + 1)
        for k, mass in enumerate(distribution):
            next_distribution[k] += (1 - value) * mass
            next_distribution[k + 1] += value * mass
        distribution = next_distribution
    return distribution


def _verify():
    rng = Random(61203)
    count = 0
    for p in (2, 3, 5, 17, 101):
        for n in (0, 1, 4, 9):
            current = [rng.choice([0, 1, rng.randrange(p)]) for _ in range(n)]
            index = ReliabilityIndex(current, stride=3, epoch_size=4, prime=p)
            for iteration in range(20 if n else 1):
                if iteration:
                    i = rng.randrange(n)
                    current[i] = rng.choice([0, 1, rng.randrange(p)])
                    index.replace(i, current[i])
                law = _direct(current)
                for k in range(-2, n + 3):
                    assert index.pmf(k) == (law[k] % p if 0 <= k <= n else 0)
                    assert index.cdf(k) == sum(law[:max(k + 1, 0)]) % p
                    count += 2
                for low in range(-1, n + 2):
                    for high in range(-1, n + 2):
                        assert index.interval(low, high) == sum(v for k, v in enumerate(law) if low <= k <= high) % p
                        count += 1
    return count


if __name__ == '__main__':
    print(f'{_verify()} modular point, threshold and interval queries passed')
    chances = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 4), 0, 1]
    prime = 65537
    index = ReliabilityIndex(chances, stride=2, epoch_size=3, prime=prime)
    for step in range(2):
        if step:
            chances[3] = Fraction(2, 3)
            index.replace(3, chances[3])
        law = _direct(chances)
        actual = (index.pmf(2), index.cdf(2), index.interval(2, 3))
        rational = (law[2], sum(law[:3]), sum(law[2:4]))
        assert actual == tuple(_field_value(x, prime) for x in rational)
        print(f'P[S=2], P[S<=2], P[2<=S<=3]: {tuple(map(str, rational))}, mod {prime}: {actual}')
