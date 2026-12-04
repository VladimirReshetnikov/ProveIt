"""Closed contextual scan actions over a commutative idempotent monoid.

`meet` may be min, max, gcd, bitwise AND/OR, or another associative,
commutative, idempotent operation. Its identity and values must be immutable.
The policy stores a constant-size tag; it never stores a scan-expression DAG.
I/P/S/C denote identity, inclusive prefix, inclusive suffix, and total-fill.
K denotes assignment to an arbitrary constant. All scans preserve length.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Callable


@dataclass(frozen=True, slots=True)
class LatticeTag:
    mode: str
    cap: Any


@dataclass(frozen=True, slots=True)
class LatticeSummary:
    length: int
    total: Any
    first: Any
    last: Any


class SemilatticeActions:
    """Policy for context_rope.Rope; policy object identity is significant."""

    def __init__(self, meet: Callable[[Any, Any], Any], identity: Any,
                 name: str = "semilattice") -> None:
        self.meet = meet
        self.identity = identity
        self.name = name

    def identity_tag(self) -> LatticeTag:
        return LatticeTag("I", self.identity)

    def is_identity(self, tag: LatticeTag) -> bool:
        return tag.mode == "I" and tag.cap == self.identity

    def prefix(self) -> LatticeTag:
        return LatticeTag("P", self.identity)

    def suffix(self) -> LatticeTag:
        return LatticeTag("S", self.identity)

    def total_fill(self) -> LatticeTag:
        return LatticeTag("C", self.identity)

    def clamp(self, value: Any) -> LatticeTag:
        return LatticeTag("I", value)

    def fill(self, value: Any) -> LatticeTag:
        return LatticeTag("K", value)

    def leaf_summary(self, value: Any) -> LatticeSummary:
        return LatticeSummary(1, value, value, value)

    def combine(self, left: LatticeSummary,
                right: LatticeSummary) -> LatticeSummary:
        return LatticeSummary(left.length + right.length,
                              self.meet(left.total, right.total),
                              left.first, right.last)

    def apply_summary(self, tag: LatticeTag,
                      summary: LatticeSummary) -> LatticeSummary:
        if tag.mode == "K":
            return LatticeSummary(summary.length, tag.cap, tag.cap, tag.cap)
        total = self.meet(summary.total, tag.cap)
        first = total if tag.mode in ("S", "C") else self.meet(summary.first, tag.cap)
        last = total if tag.mode in ("P", "C") else self.meet(summary.last, tag.cap)
        return LatticeSummary(summary.length, total, first, last)

    def apply_value(self, tag: LatticeTag, value: Any) -> Any:
        return tag.cap if tag.mode == "K" else self.meet(value, tag.cap)

    def compose(self, new: LatticeTag, old: LatticeTag,
                length: int) -> LatticeTag:
        """Return new after old; every scan fixes a constant sequence."""
        del length
        if new.mode == "K":
            return new
        cap = self.meet(new.cap, old.cap)
        if old.mode == "K":
            return LatticeTag("K", cap)
        if new.mode == "I":
            mode = old.mode
        elif old.mode == "I" or new.mode == old.mode:
            mode = new.mode
        else:
            mode = "C"
        return LatticeTag(mode, cap)

    def restrict(self, tag: LatticeTag, left: LatticeSummary,
                 right: LatticeSummary) -> tuple[LatticeTag, LatticeTag]:
        """Transport scan context across the seam using PRE-TAG summaries."""
        if tag.mode == "P":
            return tag, LatticeTag("P", self.meet(tag.cap, left.total))
        if tag.mode == "S":
            return LatticeTag("S", self.meet(tag.cap, right.total)), tag
        if tag.mode == "C":
            constant = self.meet(tag.cap, self.meet(left.total, right.total))
            fill = LatticeTag("K", constant)
            return fill, fill
        return tag, tag

    def reverse_summary(self, summary: LatticeSummary) -> LatticeSummary:
        return LatticeSummary(summary.length, summary.total,
                              summary.last, summary.first)

    def reverse_tag(self, tag: LatticeTag,
                    original_input_summary: LatticeSummary) -> LatticeTag:
        del original_input_summary
        return LatticeTag({"P": "S", "S": "P"}.get(tag.mode, tag.mode), tag.cap)


def materialized_action(policy: SemilatticeActions, tag: LatticeTag,
                        values: list[Any]) -> list[Any]:
    """Independent linear-time specification, also used as the scan baseline."""
    if tag.mode == "K":
        return [tag.cap for _ in values]
    if tag.mode == "I":
        result = list(values)
    elif tag.mode == "C":
        total = policy.identity
        for value in values:
            total = policy.meet(total, value)
        result = [total for _ in values]
    else:
        result = []
        total = policy.identity
        source = values if tag.mode == "P" else reversed(values)
        for value in source:
            total = policy.meet(total, value)
            result.append(total)
        if tag.mode == "S":
            result.reverse()
    return [policy.meet(value, tag.cap) for value in result]
