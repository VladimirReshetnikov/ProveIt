"""Small exact applications of ClampIndex's histogram representation.

cap_to_sum uses the internal histogram for a single logarithmic search; this
module belongs to the reference implementation, not a stable extension API.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Optional

from clampindex import Action, ClampIndex, Number, Stats, _check_number, _h_all


def cap_to_sum(tree: ClampIndex, target: Number,
               *, stats: Optional[Stats] = None) -> tuple[Number, ClampIndex]:
    """Return (ceiling, capped snapshot) whose exact sum equals target.

Requires a nonempty array and target <= the original total.  The returned
ceiling is the largest array value when target equals the original total;
otherwise it is the unique ceiling c with sum(min(x_i,c)) == target.
The search and resulting persistent update each cost O(log(n+2)).
"""
    _check_number(target)
    if not tree.count:
        raise ValueError("cap_to_sum requires a nonempty array")
    if target > tree.total:
        raise ValueError("a cap cannot increase the total")
    assert tree._root is not None
    h = tree._root.hist
    a: Number = 1
    b: Number = 0
    below_count = 0
    below_sum: Number = 0
    while h is not None:
        if stats is not None:
            stats.hist_visits += 1
        key = a*h.key+b
        child_a, child_b = a*h.mul, a*h.add+b
        count_left, sum_left, _ = _h_all(h.left, child_a, child_b)
        count_less = below_count + count_left
        sum_less = below_sum + sum_left
        total_at_key = sum_less + (tree.count-count_less)*key
        if target <= total_at_key:
            h = h.left
        else:
            below_count = count_less+h.multiplicity
            below_sum = sum_less+h.multiplicity*key
            h = h.right
        a, b = child_a, child_b
    ceiling = Fraction(target-below_sum) / (tree.count-below_count)
    result = tree.transform_all(Action(hi=ceiling), stats=stats)
    return ceiling, result


def winsorize(tree: ClampIndex, lower_rank: int, upper_rank: int,
               *, stats: Optional[Stats] = None) -> ClampIndex:
    """Clamp to the two given global order statistics, using zero-based ranks."""
    if lower_rank > upper_rank:
        raise ValueError("lower_rank must not exceed upper_rank")
    lo = tree.quantile(lower_rank, stats=stats)
    hi = tree.quantile(upper_rank, stats=stats)
    return tree.transform_all(Action(lo=lo, hi=hi), stats=stats)
