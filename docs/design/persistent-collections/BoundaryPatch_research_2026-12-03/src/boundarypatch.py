"""BoundaryPatch: fixed-reference persistent bulk edits with exact dirty runs.

Use Baseline.build(values), then derive immutable Version objects. Values in
this reference implementation are integers. Dense color IDs give linear-time
preprocessing; otherwise a deterministic sorted palette is used.
"""
from __future__ import annotations

from bisect import bisect_left
from dataclasses import dataclass
from typing import Iterable, Iterator

import boundary_avl as masks
import value_tree as payload


@dataclass(frozen=True, slots=True, eq=False)
class Baseline:
    values: tuple[int, ...]
    palette: tuple[int, ...]
    templates: tuple[masks.Mask, ...]
    dense: bool
    template_boundaries: int

    @classmethod
    def build(cls, values: Iterable[int], *,
              alphabet_size: int | None = None) -> Baseline:
        """Compile all literal-paint masks in O(n+sigma) retained words.

        If values are IDs in [0,alphabet_size), compilation is O(n+sigma).
        A sparse palette contains at most n labels, so its space is O(n).
        Otherwise sorted palette construction costs O(n log(n+2)); ordinary
        paint still takes deterministic O(log(n+2)) time including lookup.
        """
        baseline = tuple(values)
        if any(not isinstance(x, int) for x in baseline):
            raise TypeError("the reference implementation uses integer values")
        n = len(baseline)
        if alphabet_size is not None:
            if alphabet_size < 0 or any(not 0 <= x < alphabet_size for x in baseline):
                raise ValueError("dense values must be in [0, alphabet_size)")
            palette = tuple(range(alphabet_size))
            ids = baseline
            dense = True
        else:
            sorted_values = sorted(baseline)
            palette_list: list[int] = []
            for x in sorted_values:
                if not palette_list or palette_list[-1] != x:
                    palette_list.append(x)
            palette = tuple(palette_list)
            ids = tuple(bisect_left(palette, x) for x in baseline)
            dense = False
        boundaries: list[list[int]] = [[] for _ in palette]
        transitions = 0
        for i in range(1, n):
            if ids[i - 1] != ids[i]:
                boundaries[ids[i - 1]].append(i)
                boundaries[ids[i]].append(i)
                transitions += 1
        templates = tuple(
            masks.from_sorted_boundaries(n, bool(n and baseline[0] != c), keys)
            for c, keys in zip(palette, boundaries)
        )
        assert sum(len(x) for x in boundaries) == 2 * transitions
        return cls(baseline, palette, templates, dense, 2 * transitions)

    def initial(self) -> Version:
        return Version(self, payload.BASE, masks.uniform(len(self.values), False))

    def paint_token(self, value: int) -> PaintToken:
        """Resolve a reusable literal, O(log(sigma+2)) or O(1) in dense mode."""
        if not isinstance(value, int):
            raise TypeError("paint values must be integers")
        if self.dense:
            index = value if 0 <= value < len(self.palette) else len(self.palette)
        else:
            index = bisect_left(self.palette, value)
        if index < len(self.palette) and self.palette[index] == value:
            mask = self.templates[index]
        else:
            mask = masks.uniform(len(self.values), True)
        return PaintToken(self, value, mask, payload.Constant(value))


@dataclass(frozen=True, slots=True, eq=False)
class PaintToken:
    baseline: Baseline
    value: int
    mask: masks.Mask
    node: payload.Constant


@dataclass(frozen=True, slots=True, eq=False)
class Version:
    baseline: Baseline
    root: payload.ValueNode
    dirty: masks.Mask

    def __len__(self) -> int:
        return len(self.baseline.values)

    def _range(self, start: int, stop: int) -> None:
        if not 0 <= start <= stop <= len(self):
            raise IndexError("invalid half-open interval")

    def fork(self) -> Version:
        return self

    def at(self, index: int) -> int:
        return payload.at(self.root, self.baseline.values, index)

    def materialize(self) -> list[int]:
        return list(payload.values(self.root, self.baseline.values))

    def paint(self, start: int, stop: int, value: int,
              stats: masks.Stats | None = None) -> Version:
        self._range(start, stop)
        if start == stop:
            return self
        return self.paint_with(start, stop, self.baseline.paint_token(value), stats)

    def paint_with(self, start: int, stop: int, token: PaintToken,
                   stats: masks.Stats | None = None) -> Version:
        self._range(start, stop)
        if token.baseline is not self.baseline:
            raise ValueError("paint token belongs to another baseline")
        if start == stop:
            return self
        root = payload.replace(self.root, token.node, len(self), start, stop)
        dirty = masks.splice(self.dirty, token.mask, start, stop, stats)
        return Version(self.baseline, root, dirty)

    def copy_from(self, source: Version, start: int, stop: int,
                  stats: masks.Stats | None = None) -> Version:
        """Copy the SAME coordinates from a version sharing this exact baseline."""
        self._range(start, stop)
        if source.baseline is not self.baseline:
            raise ValueError("aligned copies require the same baseline object")
        if start == stop or source is self:
            return self
        root = payload.replace(self.root, source.root, len(self), start, stop)
        dirty = masks.splice(self.dirty, source.dirty, start, stop, stats)
        if root is self.root and dirty is self.dirty:
            return self
        return Version(self.baseline, root, dirty)

    def restore(self, start: int, stop: int,
                stats: masks.Stats | None = None) -> Version:
        return self.copy_from(self.baseline.initial(), start, stop, stats)

    def is_dirty(self, index: int, stats: masks.Stats | None = None) -> bool:
        return masks.bit(self.dirty, index, stats)

    @property
    def dirty_count(self) -> int:
        return masks.total_mass(self.dirty)

    @property
    def dirty_run_count(self) -> int:
        return masks.run_count(self.dirty)

    def dirty_rank(self, stop: int, stats: masks.Stats | None = None) -> int:
        """Number of mismatches in [0,stop)."""
        return masks.prefix_mass(self.dirty, stop, stats)

    def dirty_mass(self, start: int, stop: int,
                   stats: masks.Stats | None = None) -> int:
        return masks.mass(self.dirty, start, stop, stats)

    def select_dirty(self, rank: int, stats: masks.Stats | None = None) -> int:
        """Coordinate of the zero-based rank-th mismatch."""
        return masks.select_one(self.dirty, rank, stats)

    def dirty_runs(self, start: int = 0, stop: int | None = None,
                   stats: masks.Stats | None = None) -> Iterator[tuple[int, int]]:
        return masks.iter_runs(self.dirty, start, stop, stats)

    def select_dirty_run(self, rank: int,
                         stats: masks.Stats | None = None) -> tuple[int, int]:
        return masks.select_run(self.dirty, rank, stats)

    def rebase(self) -> Version:
        """Explicitly rebuild a new immutable reference; O(n log(n+2)) here.

        Old versions remain valid in their original baseline family. This is
        deliberately NOT a constant-time checkpoint operation.
        """
        return Baseline.build(self.materialize()).initial()

    def validate(self) -> None:
        """Linear diagnostic oracle, not part of an edit's measured work."""
        masks.validate_mask(self.dirty)
        payload.validate(self.root, len(self))
        current = self.materialize()
        expected = [x != b for x, b in zip(current, self.baseline.values)]
        assert sum(expected) == self.dirty_count
        assert list(masks.iter_runs(self.dirty)) == naive_runs(expected)


def naive_runs(bits: Iterable[bool]) -> list[tuple[int, int]]:
    """Independent linear oracle used by tests, examples, and validators."""
    result: list[tuple[int, int]] = []
    begin: int | None = None
    n = 0
    for i, value in enumerate(bits):
        n = i + 1
        if value and begin is None:
            begin = i
        elif not value and begin is not None:
            result.append((begin, i))
            begin = None
    if begin is not None:
        result.append((begin, n))
    return result
