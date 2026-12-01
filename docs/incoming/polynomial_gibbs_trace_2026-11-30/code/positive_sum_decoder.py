#!/usr/bin/env python3
"""Demonstrate the positive c.e. sum decoding lemma on a DECIDABLE toy set.

The generic decoder uses an enumerator and a rigorous interval oracle for the
total sum.  The demonstration oracle is computable because the example set is
the squares.  It does not supply an oracle for a noncomputable real.
"""
from __future__ import annotations

from fractions import Fraction
import json
from math import isqrt
from typing import Callable, Iterable


def decode_from_positive_sum(
    query: int,
    weight: Callable[[int], Fraction],
    enumerate_stage: Callable[[int], Iterable[int]],
    sum_interval: Callable[[int], tuple[Fraction, Fraction]],
    *,
    stage_limit: int = 1000,
) -> dict:
    """A finite demonstration implementation of the generic oracle reduction.

    The mathematical reduction has no stage limit.  A query is excluded only
    after a STRICT, certified residual-upper-bound < weight(query) test.
    """
    seen: set[int] = set()
    partial = Fraction(0)
    a = weight(query)
    if a <= 0:
        raise ValueError("strictly positive weights are required")
    for stage in range(1, stage_limit + 1):
        for item in enumerate_stage(stage):
            if item not in seen:
                seen.add(item)
                partial += weight(item)
        if query in seen:
            return {"query": query, "member": True, "stage": stage,
                    "reason": "enumerated", "seen": sorted(seen)}
        lo, hi = sum_interval(stage + 4)
        if lo > hi or hi < partial:
            raise ValueError("inconsistent interval oracle")
        if hi - partial < a:
            return {"query": query, "member": False, "stage": stage,
                    "reason": "strict certified residual is smaller than its positive weight",
                    "seen": sorted(seen),
                    "residual_upper": str(hi - partial), "weight": str(a)}
    raise RuntimeError("demonstration stage limit reached; no mathematical conclusion")


def demo(q: Fraction = Fraction(3, 4), maximum_query: int = 24) -> dict:
    if not 0 < q < 1:
        raise ValueError("q must lie strictly between zero and one")

    def weight(e: int) -> Fraction:
        return q ** (3 + 2 * e)

    def enumerate_stage(stage: int) -> list[int]:
        # Reveal k^2 only at stage 2^k, deliberately delaying the enumeration.
        return [(stage.bit_length() - 1) ** 2] if stage & (stage - 1) == 0 else []

    def interval(bits: int) -> tuple[Fraction, Fraction]:
        # This is a certified oracle for the TOY sum over squares.
        E = 0
        tolerance = Fraction(1, 1 << bits)
        while q ** (3 + 2 * (E + 1)) / (1 - q * q) > tolerance:
            E += 1
        lower = sum((weight(k * k) for k in range(isqrt(E) + 1)), Fraction(0))
        upper = lower + q ** (3 + 2 * (E + 1)) / (1 - q * q)
        return lower, upper

    results = [decode_from_positive_sum(e, weight, enumerate_stage, interval)
               for e in range(maximum_query + 1)]
    assert all(r["member"] == (isqrt(r["query"]) ** 2 == r["query"]) for r in results)
    return {"set": "perfect squares (decidable)", "q": str(q),
            "successive_weight_ratio": str(q * q),
            "ratio_is_greater_than_one_half": q * q > Fraction(1, 2),
            "all_queries_correct": True, "queries": results}


if __name__ == "__main__":
    print(json.dumps(demo(), indent=2))
