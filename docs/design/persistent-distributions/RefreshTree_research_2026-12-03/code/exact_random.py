"""Exact bounded geometric random variates with modest-size integer arithmetic.

The implementation deliberately uses no floating-point logarithms or acceptance
decisions and never constructs ``denominator ** remaining``.  It inverts the
geometric survival function using a lazy uniform bitstream and *certified*
dyadic interval exponentiation.  The expected cost is O(log^2(remaining + 2))
big-integer operations, rather than the optimal word-RAM bound used in the
paper's principal theorem.  See ../research/exact_random.md for the proof and
the distinction between arithmetic-operation and bit complexity.

Only ``rng.getrandbits(k)`` is required.  Exactness means exact distribution
when that method supplies independent fair bits.  A seeded Python Random is
useful for reproducible experiments, as usual, but is a pseudorandom source.
"""

from dataclasses import dataclass
from fractions import Fraction
from typing import Optional


@dataclass
class RandomStats:
    """Optional instrumentation; any assignable object with these fields works."""

    geometric_calls: int = 0
    random_bits: int = 0
    precision_rounds: int = 0
    survival_tests: int = 0
    power_multiplications: int = 0
    max_working_precision: int = 0


def _bump(stats, field: str, amount: int = 1) -> None:
    if stats is not None:
        setattr(stats, field, getattr(stats, field, 0) + amount)


def _record_precision(stats, precision: int) -> None:
    if stats is not None:
        setattr(
            stats,
            "max_working_precision",
            max(getattr(stats, "max_working_precision", 0), precision),
        )


def dyadic_power_bounds(
    numerator: int,
    denominator: int,
    exponent: int,
    precision: int,
    stats=None,
) -> tuple[int, int]:
    """Return L,H with L/2**precision <= (numerator/denominator)**exponent <= H/2**precision.

    All arguments are integers, with 0 <= numerator <= denominator,
    denominator > 0, exponent >= 0, and precision >= 0.  Directed rounding
    makes enclosure unconditional.  For exponent e >= 1 the interval width
    is at most (3e-2)/2**precision (the looser 4e bound is used by the sampler).
    The returned integers have at most precision+1 bits.
    """

    if denominator <= 0 or not 0 <= numerator <= denominator:
        raise ValueError("power base must be a rational in [0, 1]")
    if exponent < 0 or precision < 0:
        raise ValueError("exponent and precision must be nonnegative")
    scale = 1 << precision
    _record_precision(stats, precision)
    if exponent == 0 or numerator == denominator:
        return scale, scale
    if numerator == 0:
        return 0, 0

    base_lo, remainder = divmod(numerator << precision, denominator)
    base_hi = base_lo + bool(remainder)
    result_lo = result_hi = scale
    e = exponent
    while e:
        if e & 1:
            result_lo = (result_lo * base_lo) >> precision
            result_hi = min(scale, (result_hi * base_hi + scale - 1) >> precision)
            _bump(stats, "power_multiplications", 2)
        e >>= 1
        if e:
            base_lo = (base_lo * base_lo) >> precision
            base_hi = min(scale, (base_hi * base_hi + scale - 1) >> precision)
            _bump(stats, "power_multiplications", 2)
    return result_lo, result_hi


def bounded_geometric(
    prob: Fraction,
    remaining: int,
    rng,
    stats: Optional[RandomStats] = None,
) -> int:
    """Sample the first success among ``remaining`` iid Bernoulli(prob) trials.

    Return an integer in 1..remaining, or remaining+1 if all trials fail.
    The probability is an exact Fraction.  The random source need only
    implement ``getrandbits(k)``.  The function terminates almost surely for
    an independent fair-bit source.  As with exact inverse-transform
    methods, a deliberately supplied bitstream equal to a non-dyadic CDF
    boundary can force indefinite refinement; such streams have probability
    zero under the specified random source.

    Success probabilities 0 and 1 and empty intervals require no random bits.
    """

    if not isinstance(prob, Fraction):
        raise TypeError("prob must be fractions.Fraction (no implicit float conversion)")
    if not isinstance(remaining, int) or isinstance(remaining, bool) or remaining < 0:
        raise ValueError("remaining must be a nonnegative integer")
    if not 0 <= prob <= 1:
        raise ValueError("prob must lie in [0, 1]")
    _bump(stats, "geometric_calls")
    if remaining == 0 or prob == 0:
        return remaining + 1
    if prob == 1:
        return 1

    # ceil(log2(remaining + 1)); the uniform resolution starts a constant
    # factor finer than the total number of survival-function boundaries.
    log_cap = remaining.bit_length()
    uniform_bits = log_cap + 4
    uniform_prefix = rng.getrandbits(uniform_bits)
    _bump(stats, "random_bits", uniform_bits)
    survival_num = prob.denominator - prob.numerator
    survival_den = prob.denominator

    while True:
        _bump(stats, "precision_rounds")
        precision = uniform_bits + log_cap + 4
        shift = precision - uniform_bits
        u_lo = uniform_prefix << shift
        u_hi = (uniform_prefix + 1) << shift

        def survival_comparison(exponent: int):
            # True means U < (1-p)**exponent; False means the opposite.
            # None requests more bits.  U belongs to the half-open prefix
            # interval, so equality u_hi == lower is safely on the True side.
            _bump(stats, "survival_tests")
            lower, upper = dyadic_power_bounds(
                survival_num, survival_den, exponent, precision, stats
            )
            if u_hi <= lower:
                return True
            if u_lo >= upper:
                return False
            return None

        top = survival_comparison(remaining)
        if top is True:
            return remaining + 1
        ambiguous = top is None
        if not ambiguous:
            # Predicate U < (1-p)**k is True at k=0 and False at k=remaining.
            # Its last True position is exactly the number of initial failures.
            lo, hi = 0, remaining
            while hi - lo > 1:
                mid = (lo + hi) // 2
                decision = survival_comparison(mid)
                if decision is None:
                    ambiguous = True
                    break
                if decision:
                    lo = mid
                else:
                    hi = mid
            if not ambiguous:
                return lo + 1

        # Keep the SAME uniform variate, extending its prefix.  Restarting
        # with an independent uniform here would introduce selection bias.
        uniform_prefix = (uniform_prefix << 8) | rng.getrandbits(8)
        uniform_bits += 8
        _bump(stats, "random_bits", 8)

