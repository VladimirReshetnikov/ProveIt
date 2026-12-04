"""Persistent predecessor-window fingerprints, with deterministic AVL indexes.

The representation is deterministic; equality and LCE are Monte Carlo queries.
Exact distinct-parameter counts and checkable negative certificates are provided
as separate operations.  There are no third-party runtime dependencies.
"""

from __future__ import annotations

from dataclasses import dataclass
import random
import secrets
from typing import Iterable, Iterator, Optional, Sequence


PRIME = (1 << 61) - 1
Pair = tuple[int, int]
ZERO: Pair = (0, 0)


@dataclass(frozen=True, slots=True)
class Token:
    """kind='P' for a renamable parameter, kind='L' for a fixed literal."""

    kind: str
    value: int

    def __post_init__(self) -> None:
        if self.kind not in ("P", "L") or not isinstance(self.value, int):
            raise ValueError("tokens must have kind P/L and an integer value")
        if self.kind == "L" and not (0 <= self.value < PRIME):
            raise ValueError("literal codes must be injective integers in [0, PRIME)")


def P(value: int) -> Token:
    return Token("P", value)


def L(value: int) -> Token:
    return Token("L", value)


@dataclass(slots=True)
class Stats:
    """Optional operation-local diagnostics; never part of a version's state."""

    outer_visits: int = 0
    outer_nodes: int = 0
    sum_visits: int = 0
    sum_nodes: int = 0
    occurrence_visits: int = 0
    occurrence_nodes: int = 0
    logical_changes: int = 0
    cache_reads: int = 0

    @property
    def visits(self) -> int:
        return self.outer_visits + self.sum_visits + self.occurrence_visits

    @property
    def nodes(self) -> int:
        return self.outer_nodes + self.sum_nodes + self.occurrence_nodes


def _bump(stats: Optional[Stats], field: str, amount: int = 1) -> None:
    if stats is not None:
        setattr(stats, field, getattr(stats, field) + amount)


def _plus(a: Pair, b: Pair) -> Pair:
    return ((a[0] + b[0]) % PRIME, (a[1] + b[1]) % PRIME)


def _minus(a: Pair, b: Pair) -> Pair:
    return ((a[0] - b[0]) % PRIME, (a[1] - b[1]) % PRIME)


@dataclass(frozen=True, slots=True)
class _Sum:
    key: int
    count: int
    weight: Pair
    left: Optional[_Sum]
    right: Optional[_Sum]
    height: int
    total: Pair
    total_count: int


def _sh(t: Optional[_Sum]) -> int:
    return 0 if t is None else t.height


def _st(t: Optional[_Sum]) -> Pair:
    return ZERO if t is None else t.total


def _sc(t: Optional[_Sum]) -> int:
    return 0 if t is None else t.total_count


def _smk(key: int, count: int, weight: Pair, left: Optional[_Sum],
         right: Optional[_Sum], stats: Optional[Stats]) -> _Sum:
    _bump(stats, "sum_nodes")
    return _Sum(key, count, weight, left, right, 1 + max(_sh(left), _sh(right)),
                _plus(_plus(_st(left), weight), _st(right)),
                count + _sc(left) + _sc(right))


def _sbal(key: int, count: int, weight: Pair, left: Optional[_Sum],
          right: Optional[_Sum], stats: Optional[Stats]) -> _Sum:
    if _sh(left) > _sh(right) + 1:
        assert left is not None
        if _sh(left.left) >= _sh(left.right):
            nr = _smk(key, count, weight, left.right, right, stats)
            return _smk(left.key, left.count, left.weight, left.left, nr, stats)
        mid = left.right
        assert mid is not None
        nl = _smk(left.key, left.count, left.weight, left.left, mid.left, stats)
        nr = _smk(key, count, weight, mid.right, right, stats)
        return _smk(mid.key, mid.count, mid.weight, nl, nr, stats)
    if _sh(right) > _sh(left) + 1:
        assert right is not None
        if _sh(right.right) >= _sh(right.left):
            nl = _smk(key, count, weight, left, right.left, stats)
            return _smk(right.key, right.count, right.weight, nl, right.right, stats)
        mid = right.left
        assert mid is not None
        nl = _smk(key, count, weight, left, mid.left, stats)
        nr = _smk(right.key, right.count, right.weight, mid.right, right.right, stats)
        return _smk(mid.key, mid.count, mid.weight, nl, nr, stats)
    return _smk(key, count, weight, left, right, stats)


def _spopmin(t: _Sum, stats: Optional[Stats]) -> tuple[_Sum, Optional[_Sum]]:
    _bump(stats, "sum_visits")
    if t.left is None:
        return t, t.right
    item, nl = _spopmin(t.left, stats)
    return item, _sbal(t.key, t.count, t.weight, nl, t.right, stats)


def _schange(t: Optional[_Sum], key: int, dc: int, dw: Pair,
             stats: Optional[Stats]) -> Optional[_Sum]:
    """Add an integer count and modular weight, retaining zero-weight keys.

    A key can temporarily have multiplicity two while a substitution's several
    predecessor links are changed.  Only count zero removes a key.
    """
    _bump(stats, "sum_visits")
    if t is None:
        if dc <= 0:
            raise AssertionError("removal of absent predecessor record")
        return _smk(key, dc, dw, None, None, stats)
    if key < t.key:
        return _sbal(t.key, t.count, t.weight,
                     _schange(t.left, key, dc, dw, stats), t.right, stats)
    if key > t.key:
        return _sbal(t.key, t.count, t.weight, t.left,
                     _schange(t.right, key, dc, dw, stats), stats)
    count, weight = t.count + dc, _plus(t.weight, dw)
    if count < 0:
        raise AssertionError("negative predecessor multiplicity")
    if count:
        return _smk(key, count, weight, t.left, t.right, stats)
    if weight != ZERO:
        raise AssertionError("nonzero weight with zero multiplicity")
    if t.left is None:
        return t.right
    if t.right is None:
        return t.left
    successor, nr = _spopmin(t.right, stats)
    return _sbal(successor.key, successor.count, successor.weight, t.left, nr, stats)


def _ssuffix(t: Optional[_Sum], lower: int,
             stats: Optional[Stats]) -> tuple[Pair, int]:
    total, count = ZERO, 0
    while t is not None:
        _bump(stats, "sum_visits")
        if t.key < lower:
            t = t.right
        else:
            total = _plus(total, _plus(t.weight, _st(t.right)))
            count += t.count + _sc(t.right)
            t = t.left
    return total, count


def _sitems(t: Optional[_Sum]) -> Iterator[tuple[int, int, Pair]]:
    # One explicit traversal stack avoids forwarding each item through a
    # logarithmic chain of recursive generators during bottom-up construction.
    stack: list[_Sum] = []
    while t is not None or stack:
        while t is not None:
            stack.append(t)
            t = t.left
        t = stack.pop()
        yield (t.key, t.count, t.weight)
        t = t.right


def _sbuild(items: Sequence[tuple[int, int, Pair]], lo: int, hi: int,
            stats: Optional[Stats]) -> Optional[_Sum]:
    if lo == hi:
        return None
    m = (lo + hi) // 2
    key, count, weight = items[m]
    return _smk(key, count, weight, _sbuild(items, lo, m, stats),
                _sbuild(items, m + 1, hi, stats), stats)


def _smerge_build(a: Optional[_Sum], b: Optional[_Sum],
                  stats: Optional[Stats]) -> Optional[_Sum]:
    aa, bb = list(_sitems(a)), list(_sitems(b))
    merged: list[tuple[int, int, Pair]] = []
    i = j = 0
    while i < len(aa) and j < len(bb):
        if aa[i][0] < bb[j][0]:
            merged.append(aa[i]); i += 1
        elif aa[i][0] > bb[j][0]:
            merged.append(bb[j]); j += 1
        else:
            merged.append((aa[i][0], aa[i][1] + bb[j][1],
                           _plus(aa[i][2], bb[j][2])))
            i += 1; j += 1
    merged.extend(aa[i:]); merged.extend(bb[j:])
    return _sbuild(merged, 0, len(merged), stats)


@dataclass(frozen=True, slots=True)
class _Occ:
    key: tuple[int, int]
    left: Optional[_Occ]
    right: Optional[_Occ]
    height: int


def _oh(t: Optional[_Occ]) -> int:
    return 0 if t is None else t.height


def _omk(key: tuple[int, int], left: Optional[_Occ], right: Optional[_Occ],
         stats: Optional[Stats]) -> _Occ:
    _bump(stats, "occurrence_nodes")
    return _Occ(key, left, right, 1 + max(_oh(left), _oh(right)))


def _obal(key: tuple[int, int], left: Optional[_Occ], right: Optional[_Occ],
          stats: Optional[Stats]) -> _Occ:
    if _oh(left) > _oh(right) + 1:
        assert left is not None
        if _oh(left.left) >= _oh(left.right):
            return _omk(left.key, left.left, _omk(key, left.right, right, stats), stats)
        mid = left.right
        assert mid is not None
        return _omk(mid.key, _omk(left.key, left.left, mid.left, stats),
                    _omk(key, mid.right, right, stats), stats)
    if _oh(right) > _oh(left) + 1:
        assert right is not None
        if _oh(right.right) >= _oh(right.left):
            return _omk(right.key, _omk(key, left, right.left, stats), right.right, stats)
        mid = right.left
        assert mid is not None
        return _omk(mid.key, _omk(key, left, mid.left, stats),
                    _omk(right.key, mid.right, right.right, stats), stats)
    return _omk(key, left, right, stats)


def _oinsert(t: Optional[_Occ], key: tuple[int, int],
             stats: Optional[Stats]) -> _Occ:
    _bump(stats, "occurrence_visits")
    if t is None:
        return _omk(key, None, None, stats)
    if key < t.key:
        return _obal(t.key, _oinsert(t.left, key, stats), t.right, stats)
    if key > t.key:
        return _obal(t.key, t.left, _oinsert(t.right, key, stats), stats)
    return t


def _opopmin(t: _Occ, stats: Optional[Stats]) -> tuple[_Occ, Optional[_Occ]]:
    _bump(stats, "occurrence_visits")
    if t.left is None:
        return t, t.right
    item, nl = _opopmin(t.left, stats)
    return item, _obal(t.key, nl, t.right, stats)


def _odelete(t: Optional[_Occ], key: tuple[int, int],
             stats: Optional[Stats]) -> Optional[_Occ]:
    _bump(stats, "occurrence_visits")
    if t is None:
        raise AssertionError("removal of absent occurrence")
    if key < t.key:
        return _obal(t.key, _odelete(t.left, key, stats), t.right, stats)
    if key > t.key:
        return _obal(t.key, t.left, _odelete(t.right, key, stats), stats)
    if t.left is None:
        return t.right
    if t.right is None:
        return t.left
    successor, nr = _opopmin(t.right, stats)
    return _obal(successor.key, t.left, nr, stats)


def _oneighbor(t: Optional[_Occ], key: tuple[int, int], predecessor: bool,
               stats: Optional[Stats]) -> Optional[tuple[int, int]]:
    answer = None
    while t is not None:
        _bump(stats, "occurrence_visits")
        if (t.key < key) if predecessor else (t.key > key):
            answer = t.key
            t = t.right if predecessor else t.left
        else:
            t = t.left if predecessor else t.right
    return answer


def _neighbors(t: Optional[_Occ], symbol: int, position: int,
               stats: Optional[Stats]) -> tuple[int, Optional[int]]:
    a = _oneighbor(t, (symbol, position), True, stats)
    b = _oneighbor(t, (symbol, position), False, stats)
    return (a[1] if a is not None and a[0] == symbol else -1,
            b[1] if b is not None and b[0] == symbol else None)


def _obuild(keys: Sequence[tuple[int, int]], lo: int, hi: int,
            stats: Optional[Stats]) -> Optional[_Occ]:
    if lo == hi:
        return None
    m = (lo + hi) // 2
    return _omk(keys[m], _obuild(keys, lo, m, stats),
                _obuild(keys, m + 1, hi, stats), stats)


@dataclass(frozen=True, slots=True)
class _Outer:
    left: Optional[_Outer]
    right: Optional[_Outer]
    inner: Optional[_Sum]
    kinds: Pair
    literals: Pair
    parameter_count: int
    token: Optional[Token] = None
    previous: int = -1


@dataclass(frozen=True, slots=True)
class Fingerprint:
    length: int
    distances: Pair
    kinds: Pair
    literals: Pair


@dataclass(frozen=True, slots=True)
class MismatchCertificate:
    """Offsets only: rechecking uses the two original windows, not hashes."""

    kind: str
    offsets: tuple[int, ...]


@dataclass(frozen=True, slots=True, init=False)
class Family:
    """One immutable power table and two bases shared by a version family.

    With seed=None, bases are sampled independently and uniformly from
    {2,...,PRIME-2}.  A specified seed is solely a reproducibility facility, not
    an implementation of an information-theoretic random source.
    """

    n: int
    bases: Pair
    powers: tuple[Pair, ...]
    inverse_powers: tuple[Pair, ...]

    def __init__(self, n: int, *, seed: Optional[int] = None,
                 bases: Optional[Pair] = None) -> None:
        if not isinstance(n, int) or not (0 <= n < PRIME):
            raise ValueError("length must be an integer in [0, PRIME)")
        if bases is None:
            if seed is None:
                bases = (secrets.randbelow(PRIME - 3) + 2,
                         secrets.randbelow(PRIME - 3) + 2)
            else:
                rng = random.Random(seed)
                bases = (rng.randrange(2, PRIME - 1), rng.randrange(2, PRIME - 1))
        if len(bases) != 2 or any(not isinstance(b,int) or not (2 <= b <= PRIME - 2) for b in bases):
            raise ValueError("two bases in [2, PRIME-2] are required")
        bases = (bases[0], bases[1])
        object.__setattr__(self, "n", n)
        object.__setattr__(self, "bases", bases)
        powers = [(1, 1)]
        inverse_powers = [(1, 1)]
        inverse = tuple(pow(b, PRIME - 2, PRIME) for b in bases)
        for _ in range(n):
            a, c = powers[-1], inverse_powers[-1]
            powers.append((a[0] * bases[0] % PRIME, a[1] * bases[1] % PRIME))
            inverse_powers.append((c[0] * inverse[0] % PRIME,
                                   c[1] * inverse[1] % PRIME))
        object.__setattr__(self, "powers", tuple(powers))
        object.__setattr__(self, "inverse_powers", tuple(inverse_powers))

    def build(self, tokens: Iterable[Token], stats: Optional[Stats] = None) -> Index:
        data = tuple(tokens)
        if len(data) != self.n or any(not isinstance(t, Token) for t in data):
            raise ValueError("build requires exactly n Token objects")
        keys = sorted((t.value, i) for i, t in enumerate(data) if t.kind == "P")
        previous = [-1] * self.n
        for a, b in zip(keys, keys[1:]):
            if a[0] == b[0]:
                previous[b[1]] = a[1]

        def build_outer(lo: int, hi: int) -> Optional[_Outer]:
            if lo == hi:
                return None
            _bump(stats, "outer_nodes")
            if hi - lo == 1:
                token, p = data[lo], previous[lo]
                weight = self.powers[lo]
                inner = None
                if p >= 0:
                    d = lo - p
                    inner = _smk(p, 1, (d * weight[0] % PRIME, d * weight[1] % PRIME),
                                 None, None, stats)
                is_literal = token.kind == "L"
                return _Outer(None, None, inner, weight if is_literal else ZERO,
                              (token.value * weight[0] % PRIME,
                               token.value * weight[1] % PRIME) if is_literal else ZERO,
                              int(not is_literal), token, p)
            mid = (lo + hi) // 2
            left, right = build_outer(lo, mid), build_outer(mid, hi)
            assert left is not None and right is not None
            return _Outer(left, right, _smerge_build(left.inner, right.inner, stats),
                          _plus(left.kinds, right.kinds),
                          _plus(left.literals, right.literals),
                          left.parameter_count + right.parameter_count)

        return Index(self, build_outer(0, self.n), _obuild(keys, 0, len(keys), stats))


# Accumulator order: distance pair, kind pair, literal pair, parameters, repeats.
_Accum = tuple[int, int, int, int, int, int, int, int]
_AZERO: _Accum = (0, 0, 0, 0, 0, 0, 0, 0)


def _aadd(a: _Accum, b: _Accum) -> _Accum:
    return ((a[0]+b[0]) % PRIME, (a[1]+b[1]) % PRIME,
            (a[2]+b[2]) % PRIME, (a[3]+b[3]) % PRIME,
            (a[4]+b[4]) % PRIME, (a[5]+b[5]) % PRIME,
            a[6]+b[6], a[7]+b[7])


def _collect(t: Optional[_Outer], lo: int, hi: int, a: int, b: int,
             origin: int, stats: Optional[Stats]) -> _Accum:
    if t is None or a == b:
        return _AZERO
    _bump(stats, "outer_visits")
    if a <= lo and hi <= b:
        d, repeats = _ssuffix(t.inner, origin, stats)
        return (d[0], d[1], t.kinds[0], t.kinds[1], t.literals[0],
                t.literals[1], t.parameter_count, repeats)
    mid = (lo + hi) // 2
    acc = _AZERO
    if a < mid:
        acc = _collect(t.left, lo, mid, a, b, origin, stats)
    if b > mid:
        acc = _aadd(acc, _collect(t.right, mid, hi, a, b, origin, stats))
    return acc


def _leaf(t: Optional[_Outer], n: int, i: int,
          stats: Optional[Stats]) -> _Outer:
    lo, hi = 0, n
    assert t is not None
    while hi - lo > 1:
        _bump(stats, "outer_visits")
        mid = (lo + hi) // 2
        if i < mid:
            t, hi = t.left, mid
        else:
            t, lo = t.right, mid
        assert t is not None
    _bump(stats, "outer_visits")
    return t


def _replace(t: _Outer, lo: int, hi: int, position: int, old: Token, oldp: int,
             new: Token, newp: int, family: Family, stats: Optional[Stats]) -> _Outer:
    _bump(stats, "outer_visits")
    _bump(stats, "outer_nodes")
    powers = family.powers[position]
    inner = t.inner
    if oldp >= 0:
        d = position - oldp
        inner = _schange(inner, oldp, -1, ((-d*powers[0]) % PRIME,
                                          (-d*powers[1]) % PRIME), stats)
    if newp >= 0:
        d = position - newp
        inner = _schange(inner, newp, 1, (d*powers[0] % PRIME,
                                         d*powers[1] % PRIME), stats)
    oldlit, newlit = old.kind == "L", new.kind == "L"
    kind_delta = int(newlit) - int(oldlit)
    literal_delta = (new.value if newlit else 0) - (old.value if oldlit else 0)
    kinds = _plus(t.kinds, (kind_delta*powers[0] % PRIME, kind_delta*powers[1] % PRIME))
    literals = _plus(t.literals, (literal_delta*powers[0] % PRIME,
                                literal_delta*powers[1] % PRIME))
    count = t.parameter_count - kind_delta
    if hi - lo == 1:
        return _Outer(None, None, inner, kinds, literals, count, new, newp)
    mid = (lo + hi) // 2
    left, right = t.left, t.right
    assert left is not None and right is not None
    if position < mid:
        left = _replace(left, lo, mid, position, old, oldp, new, newp, family, stats)
    else:
        right = _replace(right, mid, hi, position, old, oldp, new, newp, family, stats)
    return _Outer(left, right, inner, kinds, literals, count)


@dataclass(frozen=True, slots=True)
class Index:
    family: Family
    root: Optional[_Outer]
    occurrences: Optional[_Occ]

    @property
    def n(self) -> int:
        return self.family.n

    def _position(self, i: int) -> None:
        if not isinstance(i, int) or not (0 <= i < self.n):
            raise IndexError("position outside text")

    def _window(self, left: int, right: int) -> None:
        if not (isinstance(left, int) and isinstance(right, int)
                and 0 <= left <= right <= self.n):
            raise IndexError("invalid half-open window")

    def _compatible(self, other: Index) -> None:
        if self.family.bases != other.family.bases:
            raise ValueError("fingerprints require the same two bases")

    def token(self, position: int, stats: Optional[Stats] = None) -> Token:
        self._position(position)
        token = _leaf(self.root, self.n, position, stats).token
        assert token is not None
        return token

    def tokens(self) -> tuple[Token, ...]:
        return self.window_tokens(0,self.n)

    def iter_window(self, left: int, right: int,
                    stats: Optional[Stats] = None) -> Iterator[Token]:
        """Read a window in O(length + log(n+2)) time with an explicit stack."""
        self._window(left,right)
        if left == right:
            return iter(())
        def walk() -> Iterator[Token]:
            stack = [(self.root,0,self.n)]
            while stack:
                t,lo,hi = stack.pop()
                assert t is not None
                _bump(stats,"outer_visits")
                if t.token is not None:
                    yield t.token
                    continue
                mid = (lo+hi)//2
                # Push right first so the next popped subtree is the left one.
                # Only subtrees intersecting the requested window are pushed.
                if right > mid:
                    stack.append((t.right,mid,hi))
                if left < mid:
                    stack.append((t.left,lo,mid))
        return walk()

    def window_tokens(self, left: int, right: int,
                      stats: Optional[Stats] = None) -> tuple[Token,...]:
        return tuple(self.iter_window(left,right,stats))

    def exact_window_mapping(self, left: int, other: Index, other_left: int,
                             length: int) -> Optional[dict[int,int]]:
        """Exact explicit bijection by scanning only the two requested windows.

        The traversal costs O(length + log(n+2)).  A linear expected scan cost
        additionally assumes expected constant-cost dictionary operations;
        Python's deterministic integer hashes give no such guarantee against
        adversarial identifiers.  No fingerprint is used in this method.
        """
        return exact_mapping(self.window_tokens(left,left+length),
                             other.window_tokens(other_left,other_left+length))

    def substitute(self, position: int, new: Token,
                   stats: Optional[Stats] = None) -> Index:
        self._position(position)
        if not isinstance(new, Token):
            raise TypeError("replacement must be a Token")
        leaf = _leaf(self.root, self.n, position, stats)
        old = leaf.token
        assert old is not None and self.root is not None
        if old == new:
            return self
        occurrences = self.occurrences
        edits: dict[int, tuple[Token, int]] = {}
        if old.kind == "P":
            oldp, oldsucc = _neighbors(occurrences, old.value, position, stats)
            assert oldp == leaf.previous
            if oldsucc is not None:
                edits[oldsucc] = (old, oldp)
            occurrences = _odelete(occurrences, (old.value, position), stats)
        newp = -1
        if new.kind == "P":
            newp, newsucc = _neighbors(occurrences, new.value, position, stats)
            if newsucc is not None:
                edits[newsucc] = (new, position)
            occurrences = _oinsert(occurrences, (new.value, position), stats)
        edits[position] = (new, newp)
        _bump(stats, "logical_changes", len(edits))
        root = self.root
        for i, (token, previous) in sorted(edits.items()):
            before = _leaf(root, self.n, i, stats)
            assert before.token is not None
            root = _replace(root, 0, self.n, i, before.token, before.previous,
                            token, previous, self.family, stats)
        return Index(self.family, root, occurrences)

    def whole_fingerprint(self, stats: Optional[Stats] = None) -> Fingerprint:
        _bump(stats, "cache_reads")
        if self.root is None:
            return Fingerprint(0, ZERO, ZERO, ZERO)
        return Fingerprint(self.n, _st(self.root.inner), self.root.kinds, self.root.literals)

    def fingerprint(self, left: int, right: int,
                    stats: Optional[Stats] = None) -> Fingerprint:
        self._window(left, right)
        if left == 0 and right == self.n:
            return self.whole_fingerprint(stats)
        return self.encoding_slice_fingerprint(left, right, left, stats)

    def encoding_slice_fingerprint(self, a: int, b: int, origin: int,
                                   stats: Optional[Stats] = None) -> Fingerprint:
        """Hash slice [a,b) of the encoding whose ORIGINAL window starts at origin.

        Both predecessor clipping and exponent normalization use origin.  This
        distinction is essential when bisecting a negative certificate.
        """
        self._window(a, b)
        if not isinstance(origin, int) or not (0 <= origin <= a):
            raise IndexError("encoding origin must lie in [0,a]")
        acc = _collect(self.root, 0, self.n, a, b, origin, stats)
        inv = self.family.inverse_powers[origin]
        return Fingerprint(b-a, (acc[0]*inv[0] % PRIME, acc[1]*inv[1] % PRIME),
                           (acc[2]*inv[0] % PRIME, acc[3]*inv[1] % PRIME),
                           (acc[4]*inv[0] % PRIME, acc[5]*inv[1] % PRIME))

    def distinct_parameters(self, left: int, right: int,
                            stats: Optional[Stats] = None) -> int:
        """Exact, deterministic count; it does not infer an answer from hashes."""
        self._window(left, right)
        if left == 0 and right == self.n:
            _bump(stats, "cache_reads")
            return 0 if self.root is None else self.root.parameter_count - _sc(self.root.inner)
        acc = _collect(self.root, 0, self.n, left, right, left, stats)
        return acc[6] - acc[7]

    def parameterized_equal(self, left: int, other: Index, other_left: int,
                            length: int, stats: Optional[Stats] = None) -> bool:
        """Monte Carlo: False is conclusive; True can be a fingerprint collision."""
        self._compatible(other)
        return (self.fingerprint(left, left + length, stats)
                == other.fingerprint(other_left, other_left + length, stats))

    def whole_equal(self, other: Index, stats: Optional[Stats] = None) -> bool:
        self._compatible(other)
        return self.whole_fingerprint(stats) == other.whole_fingerprint(stats)

    def parameterized_lce(self, left: int, other: Index, other_left: int,
                          limit: Optional[int] = None,
                          stats: Optional[Stats] = None) -> int:
        """Monte Carlo longest common extension, with one windowwise renaming."""
        self._compatible(other)
        self._window(left, left); other._window(other_left, other_left)
        maximum = min(self.n-left, other.n-other_left)
        if limit is None:
            limit = maximum
        if not isinstance(limit, int) or not (0 <= limit <= maximum):
            raise IndexError("invalid LCE limit")
        lo, hi = 0, limit
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if self.parameterized_equal(left, other, other_left, mid, stats):
                lo = mid
            else:
                hi = mid - 1
        return lo

    def negative_certificate(self, left: int, other: Index, other_left: int,
                             length: int, stats: Optional[Stats] = None
                             ) -> Optional[MismatchCertificate]:
        """Return a deterministic checkable witness if hashes differ.

        None means only that these hashes agree.  It is NOT an exact positive
        certificate.  The reported position need not be the first mismatch.
        """
        if self.parameterized_equal(left, other, other_left, length, stats):
            return None
        low, high = 0, length
        while high-low > 1:
            mid = (low+high)//2
            a = self.encoding_slice_fingerprint(left+low, left+mid, left, stats)
            b = other.encoding_slice_fingerprint(other_left+low, other_left+mid,
                                                other_left, stats)
            if a != b:
                high = mid
            else:
                low = mid
        first = _leaf(self.root, self.n, left+low, stats)
        second = _leaf(other.root, other.n, other_left+low, stats)
        a, b = first.token, second.token
        assert a is not None and b is not None
        if a.kind != b.kind:
            return MismatchCertificate("type", (low,))
        if a.kind == "L":
            assert a.value != b.value
            return MismatchCertificate("literal", (low,))
        da = left+low-first.previous if first.previous >= left else 0
        db = other_left+low-second.previous if second.previous >= other_left else 0
        assert da != db
        distance = min(d for d in (da, db) if d > 0)
        return MismatchCertificate("parameter_relation", (low-distance, low))

    def validate(self) -> None:
        """Expensive independent representation checks, for tests only."""
        data = self.tokens()
        expected_previous: list[int] = []
        last: dict[int, int] = {}
        for i, token in enumerate(data):
            expected_previous.append(last.get(token.value, -1) if token.kind == "P" else -1)
            if token.kind == "P":
                last[token.value] = i

        def check_occ(t: Optional[_Occ], low: Optional[tuple[int,int]] = None,
                      high: Optional[tuple[int,int]] = None) -> list[tuple[int,int]]:
            if t is None:
                return []
            assert (low is None or low < t.key) and (high is None or t.key < high)
            assert abs(_oh(t.left)-_oh(t.right)) <= 1
            assert t.height == 1 + max(_oh(t.left), _oh(t.right))
            return check_occ(t.left, low, t.key) + [t.key] + check_occ(t.right, t.key, high)

        assert check_occ(self.occurrences) == sorted((t.value,i) for i,t in enumerate(data)
                                                    if t.kind == "P")

        def check_sum(t: Optional[_Sum], low: Optional[int] = None,
                      high: Optional[int] = None) -> None:
            if t is None:
                return
            assert (low is None or low < t.key) and (high is None or t.key < high)
            assert t.count > 0 and abs(_sh(t.left)-_sh(t.right)) <= 1
            assert t.height == 1 + max(_sh(t.left), _sh(t.right))
            assert t.total == _plus(_plus(_st(t.left), t.weight), _st(t.right))
            assert t.total_count == t.count + _sc(t.left) + _sc(t.right)
            check_sum(t.left, low, t.key); check_sum(t.right, t.key, high)

        def check_outer(t: Optional[_Outer], lo: int, hi: int) -> None:
            if lo == hi:
                assert t is None
                return
            assert t is not None
            check_sum(t.inner)
            expected: dict[int, tuple[int, Pair]] = {}
            kinds = literals = ZERO
            parameters = 0
            for i in range(lo, hi):
                token, p, weight = data[i], expected_previous[i], self.family.powers[i]
                if token.kind == "P":
                    parameters += 1
                    if p >= 0:
                        c,w = expected.get(p,(0,ZERO))
                        expected[p] = c+1, _plus(w,((i-p)*weight[0] % PRIME,
                                                   (i-p)*weight[1] % PRIME))
                else:
                    kinds = _plus(kinds, weight)
                    literals = _plus(literals,(token.value*weight[0] % PRIME,
                                              token.value*weight[1] % PRIME))
            assert list(_sitems(t.inner)) == [(p,c,w) for p,(c,w) in sorted(expected.items())]
            assert (t.kinds,t.literals,t.parameter_count) == (kinds,literals,parameters)
            if hi-lo == 1:
                assert t.left is None and t.right is None
                assert t.token == data[lo] and t.previous == expected_previous[lo]
            else:
                assert t.token is None
                mid = (lo+hi)//2
                check_outer(t.left,lo,mid); check_outer(t.right,mid,hi)
        check_outer(self.root,0,self.n)


def verify_certificate(a: Index, left: int, b: Index, other_left: int,
                       length: int, certificate: MismatchCertificate) -> bool:
    """Check only the stated symbols: no fingerprint is used."""
    a._window(left,left+length); b._window(other_left,other_left+length)
    offsets = certificate.offsets
    if any(not (0 <= i < length) for i in offsets):
        return False
    if certificate.kind in ("type","literal") and len(offsets) == 1:
        x,y = a.token(left+offsets[0]), b.token(other_left+offsets[0])
        return x.kind != y.kind if certificate.kind == "type" else (
            x.kind == y.kind == "L" and x.value != y.value)
    if certificate.kind == "parameter_relation" and len(offsets) == 2:
        i,j = offsets
        if i >= j:
            return False
        x1,x2 = a.token(left+i),a.token(left+j)
        y1,y2 = b.token(other_left+i),b.token(other_left+j)
        same_x = x1.kind == x2.kind == "P" and x1.value == x2.value
        same_y = y1.kind == y2.kind == "P" and y1.value == y2.value
        return same_x != same_y
    return False


def exact_mapping(a: Sequence[Token], b: Sequence[Token]) -> Optional[dict[int,int]]:
    """Independent scan oracle / explicit positive certification.

    Return a bijection on parameters PRESENT IN THESE WINDOWS, or None.  This
    scans the windows and uses Python dictionaries; it is not a polylog query.
    Linear expected scan time assumes expected constant-cost dictionary
    operations, which deterministic integer hashing does not guarantee for
    adversarial identifiers.  Exactness does not require this time assumption.
    """
    if len(a) != len(b):
        return None
    forward: dict[int,int] = {}
    backward: dict[int,int] = {}
    for x,y in zip(a,b):
        if x.kind != y.kind:
            return None
        if x.kind == "L":
            if x.value != y.value:
                return None
        else:
            if (x.value in forward and forward[x.value] != y.value
                    or y.value in backward and backward[y.value] != x.value):
                return None
            forward[x.value] = y.value
            backward[y.value] = x.value
    return forward
