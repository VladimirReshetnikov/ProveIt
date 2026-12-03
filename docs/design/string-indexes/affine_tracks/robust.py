"""Indexed verification of affine correspondences with a bounded outlier count."""

from itertools import combinations
from operator import index


def _peel_bases(x, y, rounds):
    """Return paired samples from disjoint source bases, carrying labels in y."""
    empty = x.subrope(0, 0)
    sample = []
    for _ in range(rounds):
        basis = x.basis_offsets()
        if not basis:
            break
        for pos in basis:
            sample.append((x.subrope(pos, pos+1).points()[0],
                           y.subrope(pos, pos+1).points()[0]))
        for pos in reversed(basis):
            x, y = x.replace(pos, pos+1, empty), y.replace(pos, pos+1, empty)
    return sample


def _outside_partial_map(x, y, frame, images, k):
    """Report mismatches with the fixed partial map, aborting on mismatch k+1."""
    covered = len(frame)
    skipped = []
    offset = 0
    while len(x):
        a, b = frame.concat(x), images.concat(y)
        # Prefix equality for anchored tracks forces the chosen partial map
        # until the first vector outside its source domain.
        affine_stop = a.lcp(b) - covered
        exit_pos = next((j-covered for j in a.basis_offsets() if j >= covered), len(x))
        keep = min(affine_stop, exit_pos)
        if keep == len(x):
            break
        if len(skipped) == k:
            return None
        skipped.append(offset+keep)
        advance = keep+1
        offset += advance
        x, y = x.split(advance)[1], y.split(advance)[1]
    return tuple(skipped)


def matching_except_by_bases(x, y, k):
    """Return at most k original outlier offsets or None, by enumerating small bases.

    A source-rank r instance has at most r(k+1) sampled point pairs. The
    verifier uses at most k+1 anchored LCP queries per candidate basis.
    """
    if (x.d, x.p, len(x)) != (y.d, y.p, len(y)):
        raise ValueError("aligned tracks need the same field, dimension and length")
    k = index(k)
    if k < 0:
        raise ValueError("negative deletion budget")
    if len(x) <= k:
        return tuple(range(len(x)))
    rank = len(x.basis_offsets())
    sample = _peel_bases(x, y, k+1)
    for size in range(rank, 0, -1):
        for choice in combinations(sample, size):
            points, images = zip(*choice)
            frame = type(x)(points, d=x.d, p=x.p)
            codomain = type(y)(images, d=y.d, p=y.p)
            if len(frame.basis_offsets()) != size or len(codomain.basis_offsets()) != size:
                continue
            removed = _outside_partial_map(x, y, frame, codomain, k)
            if removed is not None:
                return removed
    return None
