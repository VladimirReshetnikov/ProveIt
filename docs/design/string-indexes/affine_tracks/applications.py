"""Two applications of exact prefix comparison under an affine bijection."""

from bisect import bisect_left
from operator import index


def _check_alignment(x, y):
    if (x.d, x.p, len(x)) != (y.d, y.p, len(y)):
        raise ValueError("aligned tracks need the same field, dimension and length")


def minimum_pieces(x, y):
    """Minimum partition into matching contiguous pieces, as half-open index pairs.

    Each piece may choose its own invertible affine map. A tie is resolved by
    taking the longest possible first piece, recursively.
    """
    _check_alignment(x, y)
    pieces = []
    start = 0
    while len(x):
        end = x.lcp(y)
        assert end >= 1  # all individual points lie in one affine orbit
        pieces.append((start, start + end))
        start += end
        x, y = x.split(end)[1], y.split(end)[1]
    return tuple(pieces)


def _original_offsets(log):
    # Undo the nesting of the successful branch's coordinate systems.
    # Only a successful return pays the quadratic reconstruction cost.
    pending = []
    while log is not None:
        j, log = log
        pending.append(j)
    holes = []
    for j in reversed(pending):
        for h in holes:
            if h > j:
                break
            j += 1
        holes.insert(bisect_left(holes, j), j)
    return tuple(holes)


def matching_except(x, y, k):
    """Return at most k original offsets to discard, or None if impossible.

    Every retained pair must agree under one common invertible affine map.
    """
    _check_alignment(x, y)
    k = index(k)
    if k < 0:
        raise ValueError("negative deletion budget")
    empty = x.subrope(0, 0)
    stack = [(x, y, k, None)]
    while stack:
        a, b, remaining, log = stack.pop()
        j = a.lcp(b)
        if j == len(a):
            return _original_offsets(log)
        if remaining == 0:
            continue
        prefix = a.split(j)[0]
        conflict = (*prefix.basis_offsets(), j)
        for h in reversed(conflict):
            stack.append((a.replace(h, h+1, empty), b.replace(h, h+1, empty),
                          remaining-1, (h, log)))
    return None
