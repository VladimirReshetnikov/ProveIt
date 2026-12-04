"""Executable finite hole-repair certificate over the prime field F_65537.

An action element (row_image, column_image) maps each target endpoint to its
source endpoint in one copy. Callers provide the finite uniform action (for
example common cyclic translations) fixing the matrix. The certificate itself
uses only the masks and the permutations. The small dense test demonstrates
how to use it on arbitrary supplied two-layer factors.
"""

from dataclasses import dataclass
from math import comb, prod

PRIME = 65537


@dataclass(frozen=True)
class RepairCertificate:
    # Copy t (starting at 1) has endpoint maps shifts[t-1].
    shifts: tuple
    row_holes: tuple
    column_holes: tuple
    row_scale: tuple
    column_scale: tuple
    lagrange: tuple


def translations(n, xor=False):
    """All common additive translations of a cyclic or binary group."""
    if n < 1 or (xor and n & (n - 1)):
        raise ValueError("XOR requires a positive power-of-two order")
    result = []
    for shift in range(n):
        image = tuple((i ^ shift) if xor else (i + shift) % n for i in range(n))
        result.append((image, image))
    return result


def _hole_polynomial(t, roots):
    """Evaluate the polynomial with the prescribed roots and value 1 at 0."""
    return prod((1 - t * pow(root, -1, PRIME)) % PRIME for root in roots) % PRIME


def _validated_masks(actions, bad_rows, bad_columns):
    n, m = map(len, actions[0])
    row_set, column_set = set(range(n)), set(range(m))
    if not bad_rows <= row_set or not bad_columns <= column_set:
        raise ValueError("hole index outside the action domain")
    masks = []
    for row_image, column_image in actions:
        if (len(row_image) != n or set(row_image) != row_set or
                len(column_image) != m or set(column_image) != column_set):
            raise ValueError("action element is not a pair of permutations")
        masks.append(tuple(i in bad_rows for i in row_image) +
                     tuple(j in bad_columns for j in column_image))
    if any(4 * sum(column) > len(actions) for column in zip(*masks)):
        raise ValueError("some endpoint has a bad image more than a quarter of the time")
    return n, m, masks


def choose_repair(actions, bad_rows, bad_columns):
    """Choose copies by exact integer conditional expectation, then interpolate."""
    actions = tuple(actions)
    if not actions or not all(len(image) for image in actions[0]):
        raise ValueError("a nonempty action on nonempty endpoints is required")
    n, m, masks = _validated_masks(actions, set(bad_rows), set(bad_columns))
    copies = 10 * (2 * (n + m) - 1).bit_length()
    if copies >= PRIME:
        raise ValueError("certificate exceeds the size of the example field")

    powers = [1] * (n + m)
    holes = [[] for _ in powers]
    shifts = []
    for t in range(1, copies + 1):
        # A hit doubles the corresponding summand of the potential.
        costs = [sum(v for v, hit in zip(powers, mask) if hit) for mask in masks]
        index = min(range(len(costs)), key=costs.__getitem__)
        shifts.append(actions[index])
        for endpoint, hit in enumerate(masks[index]):
            if hit:
                powers[endpoint] *= 2
                holes[endpoint].append(t)

    if 2 * max(map(len, holes)) >= copies:
        raise ArithmeticError("the certified degree bound did not hold")
    roots = tuple(tuple(h) for h in holes)
    nodes = range(1, copies + 1)
    scale = tuple(tuple(_hole_polynomial(t, h) for t in nodes) for h in roots)
    lagrange = tuple(((-1) ** (t - 1) * comb(copies, t)) % PRIME for t in nodes)
    return RepairCertificate(tuple(shifts), roots[:n], roots[n:],
                             scale[:n], scale[n:], lagrange)
