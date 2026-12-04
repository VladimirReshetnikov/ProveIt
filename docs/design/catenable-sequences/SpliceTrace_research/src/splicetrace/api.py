"""Convenience comparison with a bounded-history fallback.

The core compiler exposes the exact history-sensitive theorem. This wrapper
also prevents a long cancelling edit history from doing more asymptotic work
than conventional explicit permutation analysis. The materialization budget
is n history edges; no allocation proportional to n occurs on the history path.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Optional

from .core import Edit, Run, Version, coalesce_runs, identity, iter_runs
from .analysis import PairIndex


@dataclass(frozen=True)
class Comparison:
    index: PairIndex
    method: str
    history_edges: Optional[int]
    history_edges_scanned: int


def _bounded_path(a: Version, b: Version, budget: int):
    """Find a path or return None after at most budget parent traversals."""
    ascent: list[Edit] = []
    descent: list[Edit] = []
    x, y = a, b
    scanned = 0
    while x is not y:
        if scanned == budget:
            return None, scanned
        # At equal depths climb A first; B will then be deeper.
        if x.depth >= y.depth:
            assert x.parent is not None and x.edit is not None
            ascent.append(x.edit.inverse())
            x = x.parent
        else:
            assert y.parent is not None and y.edit is not None
            descent.append(y.edit)
            y = y.parent
        scanned += 1
    ascent.extend(reversed(descent))
    return ascent, scanned


def compare_versions(a: Version, b: Version) -> Comparison:
    """Analyze versions in O((h+1) log(h+2)) time, h=min(k,n).

The output maps B positions to A positions. All original IDs must belong
to the same History. After n unsuccessful history-edge traversals, the
routine materializes the current orders and uses their explicit relative
permutation. This is a specified fallback, not a claim that the true k
was determined in the fallback case. Equal root pointers certify equality.
"""
    if a.history is not b.history:
        raise ValueError("versions must belong to the same history")
    n = a.n
    if a.root is b.root:
        runs = () if n == 0 else (Run(0, n),)
        return Comparison(PairIndex(runs, n), "shared-root", 0 if a is b else None, 0)
    edits, scanned = _bounded_path(a, b, n)
    if edits is not None:
        root = identity(n)
        for edit in edits:
            root = edit.apply(root)
        runs = tuple(coalesce_runs(iter_runs(root)))
        return Comparison(PairIndex(runs, n), "history", len(edits), scanned)
    # IDs are ranks in the initial ordering, so a direct-address inverse
    # suffices. These are the only allocations proportional to n.
    positions = [0] * n
    p = 0
    for run in iter_runs(a.root):
        for t in range(run.length):
            positions[run.start + run.step * t] = p
            p += 1
    def relative_runs():
        for run in iter_runs(b.root):
            for t in range(run.length):
                yield Run(positions[run.start + run.step * t], 1)
    runs = tuple(coalesce_runs(relative_runs()))
    return Comparison(PairIndex(runs, n), "materialized", None, scanned)
