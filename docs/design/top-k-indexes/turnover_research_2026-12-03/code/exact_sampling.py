"""Almost-sure exact exponential-race scores from memoized random-bit tapes.

``ExactClock(uniform, factor)`` denotes ``factor * (-log(uniform))`` without
approximating a logarithm.  A uniform is represented by an ever-growing binary
prefix.  To compare rational factors p/q and r/s, compare U**(p*s) with
V**(r*q), after removing a common divisor from the exponents.  Integer powers
of dyadic interval endpoints certify the sign.  More bits are revealed only
while the intervals overlap.

The mathematical guarantee assumes independent unbiased bits.  Under that
model, distinct clocks have unequal scores with probability one, and every
comparison terminates with the correct result almost surely.  A bit source
with atoms, a malicious source, or two separately represented equal reals can
make comparison run forever.  There is NO worst-case bound on bit precision,
integer size, comparison time, or entropy use.  Large rational numerators or
denominators can make the integer powers prohibitively expensive.  Thus the
paper's structural O(log n) bounds count score comparisons as primitives; this
module does not turn them into constant-time bit operations.

``secrets.randbits`` is a practical default, not a mathematical certificate of
independent true randomness.  Seeded ``random.Random.getrandbits`` is useful
only for reproducible numerical validation.  A caller may supply any suitable
independent fair-bit source.  One shared stream may feed all tapes: at each
adaptively chosen request, fresh independent bits are allocated to the chosen
tape, which is the usual deferred-decisions construction of independent
preassigned tapes.

With a shared seeded pseudorandom stream, reproducibility means repeating the
same seed AND the same refinement/API-call order.  Reordering exploration of
branches can allocate different as-yet-unrevealed pseudorandom tail bits to an
item.  This does not change the ideal-bit distributional argument.  Applications
requiring an item-specific pseudorandom tape independent of exploration order
should construct each LazyUniform with its own explicitly managed source.

Memoized prefixes are shared across persistent versions.  Revealing another
prefix does not change any stored real or score; it only caches more of its
description.  Range weight scaling uses a reciprocal positive rational score
multiplier.  This class supports positive rational multiplication and adding
zero, but deliberately does not support nonzero score translations.

Fixed weights (or a schedule independent of the random tapes) give the usual
successive PPS-without-replacement / Plackett--Luce marginals.  Adaptive choices
after inspecting samples need not.  For example, with two equal-weight items,
observe the winner and double the loser's weight.  Conditional on final weights
(1,2), reused clocks select item 2 with probability 1/3, whereas a fresh sample
from those weights would select it with probability 2/3.  The deterministic
bottom-k result remains correct for the stored clocks.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import gcd
from typing import Callable, Mapping, Optional, Union
import json
import platform
import random
import secrets

Rational = Union[int, Fraction]
BitSource = Callable[[int], int]


def _positive_rational(value: Rational, what: str) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError(f"{what} must be an integer or Fraction, not a float")
    result = Fraction(value)
    if result <= 0:
        raise ValueError(f"{what} must be strictly positive")
    return result


class LazyUniform:
    """A single U in [0,1] represented by a memoized fair-bit prefix.

    The current enclosing interval is ``[prefix/2**bits,
    (prefix+1)/2**bits]``.  Endpoints are treated as closed for certification,
    so no conclusion depends on a binary expansion convention at dyadics.
    Under the ideal-bit assumption U lies in (0,1) almost surely.

    ``getrandbits(k)`` must return an integer in ``range(2**k)`` and supply
    fresh independent fair bits on each request.  The implementation checks
    the range but cannot check randomness or independence.
    """

    __slots__ = ("_source", "_prefix", "_bits", "_initial_bits")

    def __init__(self, getrandbits: Optional[BitSource] = None,
                 initial_bits: int = 8) -> None:
        if (isinstance(initial_bits, bool)
                or not isinstance(initial_bits, int) or initial_bits <= 0):
            raise ValueError("initial_bits must be a positive integer")
        source = secrets.randbits if getrandbits is None else getrandbits
        if not callable(source):
            raise TypeError("getrandbits must be callable")
        self._source = source
        self._prefix = 0
        self._bits = 0
        self._initial_bits = initial_bits

    @property
    def bits(self) -> int:
        """Number of permanently revealed bits, for diagnostics only."""
        return self._bits

    @property
    def prefix(self) -> int:
        """Revealed binary prefix interpreted as an integer."""
        return self._prefix

    def interval(self) -> tuple[Fraction, Fraction]:
        """Exact enclosing interval; this operation requests no random bits."""
        denominator = 1 << self._bits
        return (Fraction(self._prefix, denominator),
                Fraction(self._prefix + 1, denominator))

    def refine(self) -> None:
        """Reveal an initial block, then double total precision each time."""
        more = max(self._initial_bits, self._bits)
        value = self._source(more)
        if (isinstance(value, bool) or not isinstance(value, int)
                or value < 0 or value >= (1 << more)):
            raise ValueError("bit source returned an invalid integer block")
        self._prefix = (self._prefix << more) | value
        self._bits += more


def _dyadic_power_cmp(x: int, bx: int, ax: int,
                      y: int, by: int, ay: int) -> int:
    """Compare (x/2**bx)**ax and (y/2**by)**ay using integers only."""
    left, right = pow(x, ax), pow(y, ay)
    shift = by * ay - bx * ax
    if shift >= 0:
        left <<= shift
    else:
        right <<= -shift
    return (left > right) - (left < right)


@dataclass(frozen=True, eq=False, slots=True)
class ExactClock:
    """An immutable positive score ``factor * (-log(uniform))``.

    Comparisons are exact and terminate almost surely for independently drawn
    uniforms.  Distinct wrappers over the *same* uniform are compared directly
    through their factors, including exact equality.  Distinct independent
    uniforms can coincide after scaling only on a probability-zero event; in
    that event interval refinement need not terminate.
    """

    uniform: LazyUniform
    factor: Fraction = Fraction(1)
    __hash__ = None

    def __post_init__(self) -> None:
        if not isinstance(self.uniform, LazyUniform):
            raise TypeError("uniform must be a LazyUniform")
        object.__setattr__(self, "factor",
                           _positive_rational(self.factor, "clock factor"))

    def _compare(self, other: "ExactClock") -> int:
        if self.uniform is other.uniform:
            return ((self.factor > other.factor)
                    - (self.factor < other.factor))
        a = self.factor.numerator * other.factor.denominator
        b = other.factor.numerator * self.factor.denominator
        common = gcd(a, b)
        a, b = a // common, b // common
        u, v = self.uniform, other.uniform
        while True:
            # Larger U**a means smaller -log(U)*a, hence reversed signs.
            if _dyadic_power_cmp(u.prefix, u.bits, a,
                                 v.prefix + 1, v.bits, b) > 0:
                return -1
            if _dyadic_power_cmp(u.prefix + 1, u.bits, a,
                                 v.prefix, v.bits, b) < 0:
                return 1
            if u.bits <= v.bits:
                u.refine()
            else:
                v.refine()

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, ExactClock):
            return NotImplemented
        return self._compare(other) == 0

    def __lt__(self, other: object) -> bool:
        if not isinstance(other, ExactClock):
            return NotImplemented
        return self._compare(other) < 0

    def __le__(self, other: object) -> bool:
        if not isinstance(other, ExactClock):
            return NotImplemented
        return self._compare(other) <= 0

    def __gt__(self, other: object) -> bool:
        if not isinstance(other, ExactClock):
            return NotImplemented
        return self._compare(other) > 0

    def __ge__(self, other: object) -> bool:
        if not isinstance(other, ExactClock):
            return NotImplemented
        return self._compare(other) >= 0

    def __mul__(self, value: Rational) -> "ExactClock":
        return ExactClock(self.uniform,
                          self.factor * _positive_rational(value, "multiplier"))

    def __rmul__(self, value: Rational) -> "ExactClock":
        return self * value

    def __truediv__(self, value: Rational) -> "ExactClock":
        return ExactClock(self.uniform,
                          self.factor / _positive_rational(value, "divisor"))

    def __add__(self, value: Rational) -> "ExactClock":
        if (not isinstance(value, bool) and isinstance(value, (int, Fraction))
                and value == 0):
            return self
        raise TypeError("exact exponential scores support addition of zero only")

    def __radd__(self, value: Rational) -> "ExactClock":
        return self + value

    def __repr__(self) -> str:
        return (f"ExactClock(factor={self.factor!r}, "
                f"revealed_bits={self.uniform.bits})")


def build_weighted(weights: Mapping[int, Rational], k: int,
                   getrandbits: Optional[BitSource] = None,
                   initial_bits: int = 8):
    """Build a TurnoverIndex holding an exact k-item exponential-race sample.

    Weights must be positive integers/Fractions and independent of the bit
    source.  Keys are stable integer identifiers.  The returned index preserves
    each item's clock across later persistent branches.  The clocks themselves
    can be inspected as ``version.get(key)``.  Supplying seeded pseudorandom
    bits gives a reproducible implementation, not a literal continuous-law
    sampling theorem.
    """
    from turnover import TurnoverIndex

    scores = [
        (key, ExactClock(LazyUniform(getrandbits, initial_bits),
                         1 / _positive_rational(weight, "weight")))
        for key, weight in weights.items()
    ]
    return TurnoverIndex.build(scores, k)


def scale_weights(version, lo: int, hi: int, multiplier: Rational):
    """Scale weights of keys in [lo,hi); return the index's UpdateResult.

    The underlying exact scores are divided by the positive rational weight
    multiplier.  This operation reuses clocks.  It does not resample them.
    """
    value = _positive_rational(multiplier, "weight multiplier")
    return version.affine(lo, hi, a=1 / value, b=0)


def sampling_experiment(trials: int = 12000, seed: int = 20261203) -> dict:
    """Reproducible empirical check against exact small Plackett--Luce laws.

    This is numerical validation, not a proof or a true-randomness claim.
    """
    if trials <= 0:
        raise ValueError("trials must be positive")
    rng = random.Random(seed)
    weights = {0: Fraction(1), 1: Fraction(2), 2: Fraction(3)}
    total = sum(weights.values())
    expected = {}
    for i in weights:
        for j in weights:
            if i < j:
                expected[(i, j)] = (weights[i] / total * weights[j]
                                    / (total - weights[i])
                                    + weights[j] / total * weights[i]
                                    / (total - weights[j]))
    observed: Counter = Counter()
    total_bits, maximum_bits = 0, 0
    for _ in range(trials):
        version = build_weighted(weights, 2, rng.getrandbits)
        selected = tuple(key for key, _ in version.selected_items())
        observed[selected] += 1
        for key in weights:
            bits = version.get(key).uniform.bits
            total_bits += bits
            maximum_bits = max(maximum_bits, bits)
    rows = []
    for subset, probability in sorted(expected.items()):
        frequency = observed[subset] / trials
        rows.append({"subset": list(subset),
                     "expected_rational": str(probability),
                     "expected": float(probability),
                     "observed_count": observed[subset],
                     "observed_frequency": frequency,
                     "absolute_error": abs(frequency - float(probability))})
    return {"method": "dyadic interval comparison using integer powers",
            "randomness": "seeded pseudorandom bits; empirical validation only",
            "python": platform.python_version(),
            "reproducibility": "same code, seed, and refinement/API-call order",
            "seed": seed, "trials": trials, "n": 3, "k": 2,
            "weights": [1, 2, 3], "distribution_checks": rows,
            "total_revealed_bits": total_bits,
            "mean_revealed_bits_per_item": total_bits / (trials * 3),
            "maximum_revealed_bits_per_item": maximum_bits,
            "bit_complexity_claim": "none; diagnostics describe this run only"}


if __name__ == "__main__":
    import argparse
    from pathlib import Path
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--trials", type=int, default=12000)
    parser.add_argument("--seed", type=int, default=20261203)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    serialized = json.dumps(sampling_experiment(args.trials, args.seed),
                            indent=2, sort_keys=True) + "\n"
    if args.output is None:
        print(serialized, end="")
    else:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(serialized, encoding="utf-8")
