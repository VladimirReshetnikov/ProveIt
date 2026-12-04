"""Exact reduction of integer two-terminal series-parallel gadgets.

Construct profiles bottom up with edge(length), series(left, right, supply),
parallel(left, right), and reverse(profile). Each gadget is private to one
edge of a simple cactus skeleton. GadgetTransport accepts (u, v, profile)
triples and the original skeleton-vertex supplies. Updates are temporary
balanced changes at skeleton vertices. Displayed costs use original units.
"""

from dataclasses import dataclass
from heapq import merge
from itertools import groupby

if __package__:
    from .transport import CactusTransport
else:
    from transport import CactusTransport


@dataclass(frozen=True)
class Gadget:
    """With start-port divergence y, twice the cost is c + sum(w*abs(y-x))."""

    internal_supply: int
    constant: int
    atoms: tuple  # Sorted distinct (x, w), w the doubled synthetic length.

    def cost2(self, y):
        return self.constant + sum(w * abs(y - x) for x, w in self.atoms)


def _coalesce(sorted_atoms):
    return tuple((x, sum(w for _, w in items))
                 for x, items in groupby(sorted_atoms, key=lambda pair: pair[0]))


def edge(length):
    if not isinstance(length, int) or length <= 0:
        raise ValueError("a primitive edge needs a positive integer length")
    return Gadget(0, 0, ((0, 2 * length),))


def reverse(gadget):
    b = gadget.internal_supply
    return Gadget(b, gadget.constant,
                  tuple((-b - x, w) for x, w in reversed(gadget.atoms)))


def series(left, right, supply=0):
    if not isinstance(supply, int):
        raise ValueError("the shared vertex needs an integer supply")
    shift = left.internal_supply + supply
    translated = ((x - shift, w) for x, w in right.atoms)
    return Gadget(shift + right.internal_supply, left.constant + right.constant,
                  _coalesce(merge(left.atoms, translated)))


def _dual(g):
    """For G=twice the primal profile, pieces of G*(s) as (right end, slope)."""
    extent = sum(w for _, w in g.atoms)
    end = -extent
    pieces = []
    for knot, weight in g.atoms:
        end += 2 * weight
        pieces.append((end, knot))
    return extent, pieces


def parallel(left, right):
    """Infimal convolution by overlaying the two dual profiles in slope order."""
    extent_a, pieces_a = _dual(left)
    extent_b, pieces_b = _dual(right)
    limit = min(extent_a, extent_b)
    s = -limit
    i = j = 0
    while pieces_a[i][0] <= s:
        i += 1
    while pieces_b[j][0] <= s:
        j += 1
    x = pieces_a[i][1]
    y = pieces_b[j][1]
    dual_value = s * (x + y) - left.cost2(x) - right.cost2(y)
    lowest = dual_value
    atoms = []
    while s < limit:
        end_a, x = pieces_a[i]
        end_b, y = pieces_b[j]
        stop = min(end_a, end_b, limit)
        width = stop - s
        # All endpoints are twice integer slopes in the physical cost.
        if width % 2:
            raise ArithmeticError("nonintegral slope in integer gadget")
        atoms.append((x + y, width // 2))
        dual_value += width * (x + y)
        lowest = min(lowest, dual_value)
        i += end_a == stop
        j += end_b == stop
        s = stop
    knots = _coalesce(atoms)
    constant = -lowest - sum(w * abs(x) for x, w in knots)
    return Gadget(left.internal_supply + right.internal_supply, constant, knots)


def reduce_cactus(baseline, gadgets):
    """Return integer (edges, balances, offset) for the doubled-cost cactus."""
    balances = list(baseline)
    n = len(balances)
    edges = []
    offset = 0
    if not n or any(not isinstance(b, int) for b in balances):
        raise ValueError("skeleton balances must be an integer vector")
    for source, target, gadget in gadgets:
        if not (0 <= source < n and 0 <= target < n and source != target):
            raise ValueError("invalid skeleton endpoints")
        balances[source] -= gadget.atoms[0][0]
        balances[target] += gadget.internal_supply + gadget.atoms[-1][0]
        offset += gadget.constant
        previous = source
        for index, (x, weight) in enumerate(gadget.atoms):
            following = target
            if index + 1 < len(gadget.atoms):
                following = len(balances)
                balances.append(x - gadget.atoms[index + 1][0])
            edges.append((previous, following, weight))
            previous = following
    if sum(balances):
        raise ValueError("supplies across the full network must sum to zero")
    return edges, balances, offset


class GadgetTransport:
    """Sensitivity oracle on a cactus of compiled two-terminal gadgets."""

    def __init__(self, baseline, gadgets):
        self.n = len(baseline)
        edges, supplies, self.offset = reduce_cactus(baseline, gadgets)
        self.index = CactusTransport(len(supplies), edges, supplies)

    def query(self, changes):
        items = list(changes.items() if hasattr(changes, "items") else changes)
        if any(not isinstance(v, int) or not 0 <= v < self.n for v, _ in items):
            raise ValueError("only original skeleton vertices may be edited")
        cost2 = self.index.query(items) + self.offset
        if cost2 % 2:
            raise ArithmeticError("nonintegral optimum for integer data")
        return cost2 // 2
