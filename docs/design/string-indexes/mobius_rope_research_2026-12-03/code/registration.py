"""Exact registration with a bounded number of aligned outliers.

The search uses at most three accepted correspondences and a first-mismatch
oracle.  It explores O((k+1)^4) states for a budget of k outliers.  With the
paper's dynamic-string backend this costs O((k+1)^4 log H) field/word
operations after indexing.  The supplied TokenBackend scans for LCP, so
this executable is a correctness prototype and does not realize that
query-time bound.

Original offsets are tracked by an implicit persistent rank tree.  Its
initial state is empty and each paired deletion allocates O(log n) nodes;
it does not construct an array of n labels.  All inputs remain valid.
"""

from __future__ import annotations

from dataclasses import dataclass

from projective import Matrix, Point, apply_matrix, frame_map, normalize_matrix
from rope import MobiusRope, Version


@dataclass(frozen=True, slots=True)
class _Removed:
    count: int
    left: _Removed | None = None
    right: _Removed | None = None


def _removed_count(node: _Removed | None) -> int:
    return 0 if node is None else node.count


@dataclass(frozen=True, slots=True)
class IndexMask:
    """The surviving original indices from [0,n), with persistent selection.

    A missing subtree has no deleted positions.  ``remove_rank(i)`` removes
    the i-th surviving position and returns its original offset and a new
    mask.  Both selection and removal take O(log(2+n)) time and removal
    creates O(log(2+n)) nodes.
    """

    n: int
    root: _Removed | None = None

    def __post_init__(self):
        if not isinstance(self.n, int) or self.n < 0:
            raise ValueError("the original length must be nonnegative")

    def __len__(self):
        return self.n - _removed_count(self.root)

    def select(self, rank: int) -> int:
        if not 0 <= rank < len(self):
            raise IndexError(rank)
        lo, hi, node = 0, self.n, self.root
        while hi - lo > 1:
            mid = (lo + hi) // 2
            left = None if node is None else node.left
            right = None if node is None else node.right
            left_live = mid - lo - _removed_count(left)
            if rank < left_live:
                hi, node = mid, left
            else:
                lo, node, rank = mid, right, rank - left_live
        return lo

    def remove_rank(self, rank: int) -> tuple[int, IndexMask]:
        if not 0 <= rank < len(self):
            raise IndexError(rank)

        def remove(node, lo, hi, current_rank):
            if hi - lo == 1:
                assert _removed_count(node) == 0
                return lo, _Removed(1)
            mid = (lo + hi) // 2
            left = None if node is None else node.left
            right = None if node is None else node.right
            left_live = mid - lo - _removed_count(left)
            if current_rank < left_live:
                original, left = remove(left, lo, mid, current_rank)
            else:
                original, right = remove(right, mid, hi, current_rank - left_live)
            return original, _Removed(_removed_count(left) + _removed_count(right),
                                      left, right)

        original, root = remove(self.root, 0, self.n, rank)
        return original, IndexMask(self.n, root)


@dataclass(frozen=True, slots=True)
class _Deleted:
    index: int
    previous: _Deleted | None


@dataclass(frozen=True, slots=True)
class Registration:
    """A witness and its exact mismatch offsets in the original pair."""

    matrix: Matrix
    outliers: tuple[int, ...]


@dataclass(slots=True)
class SearchStats:
    examined_states: int = 0
    first_mismatch_queries: int = 0
    anchor_branches: int = 0
    deletion_branches: int = 0
    max_anchors: int = 0


def fixed_map_lcp(arena: MobiusRope, source: Version, target: Version,
                  matrix) -> int:
    """Length of the longest prefix on which this particular map works.

    One invariant-code LCP and at most three point transformations suffice.
    Thus the query is O(1) with the paper's dynamic-string backend.  With
    the supplied backend it includes that backend's exact token scan.
    Unequal lengths are allowed; the answer is capped by the shorter one.
    """
    arena._check_owner(source, target)
    matrix = normalize_matrix(matrix, arena.field)
    length = arena.lcp(source, target)
    if length == 0:
        return 0
    assert source.coords is not None and target.coords is not None
    for ordinal, (position, x) in enumerate(source.coords.head):
        if position >= length:
            break
        target_position, y = target.coords.head[ordinal]
        # Matching code prefixes force the same first-distinct event offsets.
        assert target_position == position
        if apply_matrix(matrix, x, arena.field) != y:
            return position
    return length


def infeasibility_certificate(arena: MobiusRope, source: Version,
                              target: Version) -> tuple[int, ...] | None:
    """Return at most four offsets no one projectivity can fit, or None.

    The returned certificate consists of the first <=3 distinct source
    events in the maximal feasible prefix, followed by its first failure.
    It is a certificate of infeasibility, not a list of all mismatches.
    """
    arena._check_owner(source, target)
    if len(source) != len(target):
        raise ValueError("aligned sequences must have equal length")
    length = arena.lcp(source, target)
    if length == len(source):
        return None
    assert source.coords is not None
    anchors = tuple(i for i, _ in source.coords.head if i < length)
    return anchors + (length,)


@dataclass(frozen=True, slots=True)
class _State:
    source: Version
    target: Version
    mask: IndexMask
    source_frame: tuple[Point, ...]
    target_frame: tuple[Point, ...]
    budget: int
    deleted: _Deleted | None


def register(arena: MobiusRope, source: Version, target: Version,
             max_outliers: int, *, stats: SearchStats | None = None
             ) -> Registration | None:
    """Find a projectivity with <=max_outliers aligned mismatches, if any.

    This is a bounded decision/search routine: the returned witness need
    not minimize the number of outliers when several witnesses satisfy
    the supplied budget.  Returned ``outliers`` are the exact mismatches
    of the returned witness, sorted in original-index order.

    Search is deterministic (inlier branch first), exact, and iterative;
    a large deletion budget does not consume Python recursion depth.
    """
    arena._check_owner(source, target)
    if len(source) != len(target):
        raise ValueError("aligned sequences must have equal length")
    if not isinstance(max_outliers, int) or max_outliers < 0:
        raise ValueError("the outlier budget must be a nonnegative integer")
    if stats is None:
        stats = SearchStats()
    max_outliers = min(max_outliers, len(source))
    empty = arena.make(())
    stack = [_State(source, target, IndexMask(len(source)), (), (),
                    max_outliers, None)]

    while stack:
        state = stack.pop()
        stats.examined_states += 1
        stats.max_anchors = max(stats.max_anchors, len(state.source_frame))
        matrix = frame_map(state.source_frame, state.target_frame, arena.field)
        stats.first_mismatch_queries += 1
        index = fixed_map_lcp(arena, state.source, state.target, matrix)
        if index == len(state.source):
            # Every undeleted correspondence is satisfied.  Only inspect
            # the at most k deleted offsets to return the exact mismatch set.
            outliers = []
            deleted = state.deleted
            while deleted is not None:
                x = arena.points.get(source.coords, deleted.index)
                y = arena.points.get(target.coords, deleted.index)
                if apply_matrix(matrix, x, arena.field) != y:
                    outliers.append(deleted.index)
                deleted = deleted.previous
            return Registration(matrix, tuple(sorted(outliers)))

        x = arena.points.get(state.source.coords, index)
        y = arena.points.get(state.target.coords, index)

        # Push the deletion branch first so the inlier branch is explored
        # first by the LIFO stack.  Accepted anchors never mismatch their
        # extension, and therefore can never be deleted by this routine.
        if state.budget:
            original, mask = state.mask.remove_rank(index)
            shortened_source = arena.splice(state.source, index, index + 1, empty)
            shortened_target = arena.splice(state.target, index, index + 1, empty)
            stats.deletion_branches += 1
            stack.append(_State(
                shortened_source, shortened_target, mask,
                state.source_frame, state.target_frame, state.budget - 1,
                _Deleted(original, state.deleted),
            ))

        # A compatible new correspondence must add a new distinct source
        # AND target.  With three anchors the map is already unique.
        if (len(state.source_frame) < 3
                and x not in state.source_frame and y not in state.target_frame):
            stats.anchor_branches += 1
            stack.append(_State(
                state.source, state.target, state.mask,
                state.source_frame + (x,), state.target_frame + (y,),
                state.budget, state.deleted,
            ))

    return None


if __name__ == "__main__":
    from projective import PrimeField, transform

    field = PrimeField(101)
    arena = MobiusRope(field)
    data = (None, 0, 1, 2, 0, 3, 7, 11, 2, 1)
    image = list(transform(data, (2, 1, 1, 1), field))
    image[4], image[8] = 19, 23
    stats = SearchStats()
    answer = register(arena, arena.make(data), arena.make(image), 2, stats=stats)
    print(answer)
    print(stats)
