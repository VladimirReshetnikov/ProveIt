"""Exact geometric skipping with rational arithmetic and unbiased random bits.

The algorithm specializes the block/rejection construction of Bringmann and
Friedrich, ICALP 2013, to constant-word rational input.  No floating-point
logarithm, approximate probability, or eager denominator**remaining is used.

For an exponent n with n*p <= 1, the alternating expansion of (1-p)**n
has decreasing term magnitudes at most 1/j!.  Consecutive partial sums give
rigorous bounds.  A lazily exposed uniform binary fraction decides the coin
as soon as its interval is disjoint from the probability interval.

The shared denominator representation avoids gcd normalization in the loop.
At iteration j the exact partial sum is S_j / b**j, where p = a/b and
S_j = b*S_(j-1) + (-1)**j * binom(n,j) * a**j.

Under constant-word rational inputs and a word-sized exponent, the expected
number of word operations is O(1): the probability of needing more than j
terms is at most 1/j! + 2**(1-j), while arithmetic on the O(j)-word integers
costs a polynomial in j.  With arbitrary Python integers this is exact, but
bit costs depend on the input bit lengths.  Rare long executions can use
O(n) input-sized words; that is temporary workspace, not persistent allocation.

References:
  K. Bringmann and T. Friedrich (2013), Exact and Efficient Generation of
  Geometric Random Variates and Random Graphs, ICALP, pp. 267--278.
  https://doi.org/10.1007/978-3-642-39206-1_23
  https://hpi.de/friedrich/docs/publications/2013/ICALP_a.pdf
  Especially Theorem 5 and Section 3, Algorithm 1 and Lemmas 3--5.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Protocol


class RandomBits(Protocol):
    def getrandbits(self, k: int) -> int: ...


@dataclass
class SeriesStats:
    """Counters measure mathematical operations, not CPU instructions.

    max_operand_bits tracks selected live series integers.  It excludes
    temporary comparison products and is not a peak-memory measurement.
    """

    geometric_calls: int = 0
    random_bits: int = 0
    survival_tests: int = 0
    power_coin_calls: int = 0
    series_terms: int = 0
    max_series_terms: int = 0
    max_operand_bits: int = 0
    block_tests: int = 0
    rejection_proposals: int = 0
    exact_fallbacks: int = 0


def _bump(stats: Any, name: str, amount: int = 1) -> None:
    if stats is None:
        return
    if isinstance(stats, dict):
        stats[name] = stats.get(name, 0) + amount
    else:
        setattr(stats, name, getattr(stats, name, 0) + amount)


def _maximum(stats: Any, name: str, value: int) -> None:
    if stats is None:
        return
    if isinstance(stats, dict):
        stats[name] = max(stats.get(name, 0), value)
    else:
        setattr(stats, name, max(getattr(stats, name, 0), value))


def _bits(rng: RandomBits, count: int, stats: Any) -> int:
    _bump(stats, "random_bits", count)
    return rng.getrandbits(count)


def _randbelow(bound: int, rng: RandomBits, stats: Any) -> int:
    """Uniform integer in range(bound), with explicitly counted random bits."""
    if bound <= 0:
        raise ValueError("positive bound required")
    if bound == 1:
        return 0
    width = (bound - 1).bit_length()
    while True:
        candidate = _bits(rng, width, stats)
        if candidate < bound:
            return candidate


def _power_coin(a: int, b: int, n: int, rng: RandomBits, stats: Any) -> bool:
    """Return Bernoulli((1-a/b)**n); caller ensures 0<=a<=b and n*a<=b."""
    _bump(stats, "power_coin_calls")
    _bump(stats, "survival_tests")
    if n == 0 or a == 0:
        return True
    if a == b:
        return False
    if n == 1:
        return _randbelow(b, rng, stats) < b - a

    # Exact current probability interval.  The uniform variable starts at [0,1).
    low_num, low_den = 0, 1
    high_num, high_den = 1, 1
    coefficient = a_power = b_power = partial_num = 1
    prefix = 0
    for j in range(1, n + 1):
        coefficient = coefficient * (n - j + 1) // j
        a_power *= a
        b_power *= b
        term_num = coefficient * a_power
        partial_num = b * partial_num + (-term_num if j & 1 else term_num)
        if j & 1:
            low_num, low_den = partial_num, b_power
        else:
            high_num, high_den = partial_num, b_power
        if j == n:
            low_num = high_num = partial_num
            low_den = high_den = b_power

        _bump(stats, "series_terms")
        _maximum(stats, "max_series_terms", j)
        _maximum(stats, "max_operand_bits", max(
            coefficient.bit_length(), a_power.bit_length(), b_power.bit_length(),
            term_num.bit_length(), partial_num.bit_length()))
        prefix = (prefix << 1) | _bits(rng, 1, stats)
        # U belongs to [prefix/2**j, (prefix+1)/2**j), almost surely.
        if (prefix + 1) * low_den <= low_num << j:
            return True
        if prefix * high_den >= high_num << j:
            return False

        if j == n:
            # The polynomial is exact.  Complete the conditional uniform coin
            # with finite-width integer rejection; avoid an unbounded bitstream.
            residual_num = (partial_num << j) - prefix * b_power
            assert 0 < residual_num < b_power
            _bump(stats, "exact_fallbacks")
            return _randbelow(b_power, rng, stats) < residual_num
    raise AssertionError("finite polynomial loop must return")


def bernoulli_power_one_minus(
    prob: Fraction, exponent: int, rng: RandomBits, stats: Any = None
) -> bool:
    """An exact coin with probability (1-prob)**exponent.

    Requires 0<=prob<=1 and exponent*prob<=1.  Expected work is constant
    in the exponent when numerator, denominator and exponent occupy O(1)
    machine words.  Arbitrary rational inputs remain exact.
    """
    prob = Fraction(prob)
    if not isinstance(exponent, int) or exponent < 0:
        raise ValueError("exponent must be a nonnegative integer")
    if not 0 <= prob <= 1:
        raise ValueError("probability must lie in [0,1]")
    if exponent * prob.numerator > prob.denominator:
        raise ValueError("alternating-series coin requires exponent*prob <= 1")
    return _power_coin(prob.numerator, prob.denominator, exponent, rng, stats)


def bounded_geometric(
    prob: Fraction, remaining: int, rng: RandomBits, stats: Any = None
) -> int:
    """First success in `remaining` independent prob-coins, or remaining+1.

    If 1<=j<=remaining, returns j with probability prob*(1-prob)**(j-1).
    The sentinel remaining+1 has probability (1-prob)**remaining.
    Uses only rng.getrandbits and integer arithmetic.

    Full blocks have length L=2**floor(log2(1/prob)), hence 1/2<prob*L<=1.
    Test whether all L trials fail.  In the first successful block, sample a
    uniform zero-based position u and accept it with probability (1-prob)**u.
    This yields the correct geometric law conditioned on a hit in that block.
    Full block tests and rejection proposals each have constant expected count.
    """
    prob = Fraction(prob)
    if not isinstance(remaining, int) or remaining < 0:
        raise ValueError("remaining must be a nonnegative integer")
    if not 0 <= prob <= 1:
        raise ValueError("probability must lie in [0,1]")
    _bump(stats, "geometric_calls")
    if remaining == 0 or prob == 0:
        return remaining + 1
    if prob == 1:
        return 1

    a, b = prob.numerator, prob.denominator
    inverse_floor = b // a
    full_block = 1 << (inverse_floor.bit_length() - 1)
    offset = 0
    while offset < remaining:
        length = min(full_block, remaining - offset)
        _bump(stats, "block_tests")
        if _power_coin(a, b, length, rng, stats):
            offset += length
            continue
        while True:
            _bump(stats, "rejection_proposals")
            position = _randbelow(length, rng, stats)
            if _power_coin(a, b, position, rng, stats):
                return offset + position + 1
    return remaining + 1


def bernoulli_success_positions(
    prob: Fraction, count: int, rng: RandomBits, stats: Any = None
):
    """Yield zero-based successes without examining each trial."""
    if count < 0:
        raise ValueError("count must be nonnegative")
    offset = 0
    while offset < count:
        gap = bounded_geometric(prob, count - offset, rng, stats)
        if gap > count - offset:
            return
        offset += gap
        yield offset - 1
