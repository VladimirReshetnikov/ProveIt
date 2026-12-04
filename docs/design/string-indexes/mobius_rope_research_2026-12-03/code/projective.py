"""Exact semantic reference for projective sequence matching.

Points of P^1(F) are represented by a field scalar, or by ``None`` for
infinity.  A matrix is a flat tuple ``(a, b, c, d)`` acting by
``x -> (a*x+b)/(c*x+d)`` in homogeneous coordinates.  Every operation is
exact: rational arithmetic uses fractions.Fraction and finite-field
arithmetic uses residues modulo a prime.

This module implements the algebra and a deliberately simple linear
encoder.  It does not claim the dynamic-string complexity of the paper.
The direct witness and LCP routines do not use the encoder and serve as
independent correctness oracles.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import isqrt
from typing import Iterable, Iterator, Sequence, TypeAlias


Scalar: TypeAlias = int | Fraction
Point: TypeAlias = Scalar | None
Matrix: TypeAlias = tuple[Scalar, Scalar, Scalar, Scalar]
Token: TypeAlias = tuple[str] | tuple[str, int] | tuple[str, Scalar]
State: TypeAlias = tuple[Point, ...]


@dataclass(frozen=True)
class RationalField:
    """The exact rational field; arithmetic costs are not unit bit costs."""

    def scalar(self, value: Scalar) -> Fraction:
        return Fraction(value)

    def add(self, x: Scalar, y: Scalar) -> Fraction:
        return self.scalar(x) + self.scalar(y)

    def sub(self, x: Scalar, y: Scalar) -> Fraction:
        return self.scalar(x) - self.scalar(y)

    def mul(self, x: Scalar, y: Scalar) -> Fraction:
        return self.scalar(x) * self.scalar(y)

    def div(self, x: Scalar, y: Scalar) -> Fraction:
        return self.scalar(x) / self.scalar(y)

    def neg(self, x: Scalar) -> Fraction:
        return -self.scalar(x)


@dataclass(frozen=True)
class PrimeField:
    """The exact prime field F_p, intended for the reproducible small tests.

    Primality is checked by trial division at construction; this validation
    procedure is deliberately not a large-prime generation algorithm.
    """

    p: int

    def __post_init__(self) -> None:
        if not isinstance(self.p, int) or self.p < 2:
            raise ValueError("the modulus must be a prime integer")
        if any(self.p % q == 0 for q in range(2, isqrt(self.p) + 1)):
            raise ValueError("the modulus must be prime")

    def scalar(self, value: Scalar) -> int:
        if isinstance(value, int):
            return value % self.p
        value = Fraction(value)
        denominator = value.denominator % self.p
        if denominator == 0:
            raise ZeroDivisionError("scalar denominator vanishes modulo p")
        return (value.numerator % self.p) * pow(denominator, -1, self.p) % self.p

    def add(self, x: Scalar, y: Scalar) -> int:
        return (self.scalar(x) + self.scalar(y)) % self.p

    def sub(self, x: Scalar, y: Scalar) -> int:
        return (self.scalar(x) - self.scalar(y)) % self.p

    def mul(self, x: Scalar, y: Scalar) -> int:
        return self.scalar(x) * self.scalar(y) % self.p

    def div(self, x: Scalar, y: Scalar) -> int:
        denominator = self.scalar(y)
        if denominator == 0:
            raise ZeroDivisionError("division by zero in the prime field")
        return self.scalar(x) * pow(denominator, -1, self.p) % self.p

    def neg(self, x: Scalar) -> int:
        return -self.scalar(x) % self.p


Field: TypeAlias = RationalField | PrimeField
QQ = RationalField()


def normalize_point(x: Point, field: Field = QQ) -> Point:
    return None if x is None else field.scalar(x)


def homogeneous(x: Point, field: Field = QQ) -> tuple[Scalar, Scalar]:
    x = normalize_point(x, field)
    if x is None:
        return field.scalar(1), field.scalar(0)
    return x, field.scalar(1)


def from_homogeneous(u: Scalar, v: Scalar, field: Field = QQ) -> Point:
    u, v = field.scalar(u), field.scalar(v)
    if u == 0 and v == 0:
        raise ValueError("(0,0) does not represent a projective point")
    return None if v == 0 else field.div(u, v)


def determinant(x: Point, y: Point, field: Field = QQ) -> Scalar:
    """Determinant of the canonical homogeneous representatives of x,y."""
    xu, xv = homogeneous(x, field)
    yu, yv = homogeneous(y, field)
    return field.sub(field.mul(xu, yv), field.mul(xv, yu))


def normalize_matrix(matrix: Sequence[Scalar], field: Field = QQ) -> Matrix:
    """Validate invertibility and choose the first-nonzero-entry = 1 gauge."""
    if len(matrix) != 4:
        raise ValueError("a projective matrix has four entries")
    a, b, c, d = (field.scalar(z) for z in matrix)
    if field.sub(field.mul(a, d), field.mul(b, c)) == 0:
        raise ValueError("a projective matrix must be invertible")
    pivot = next(z for z in (a, b, c, d) if z != 0)
    return tuple(field.div(z, pivot) for z in (a, b, c, d))  # type: ignore[return-value]


def identity_matrix(field: Field = QQ) -> Matrix:
    return normalize_matrix((1, 0, 0, 1), field)


def apply_matrix(matrix: Sequence[Scalar], x: Point, field: Field = QQ) -> Point:
    a, b, c, d = normalize_matrix(matrix, field)
    u, v = homogeneous(x, field)
    return from_homogeneous(
        field.add(field.mul(a, u), field.mul(b, v)),
        field.add(field.mul(c, u), field.mul(d, v)),
        field,
    )


def compose_matrices(
    left: Sequence[Scalar], right: Sequence[Scalar], field: Field = QQ
) -> Matrix:
    """Return left after right, i.e. the ordinary product left * right."""
    a, b, c, d = normalize_matrix(left, field)
    e, f, g, h = normalize_matrix(right, field)
    return normalize_matrix(
        (
            field.add(field.mul(a, e), field.mul(b, g)),
            field.add(field.mul(a, f), field.mul(b, h)),
            field.add(field.mul(c, e), field.mul(d, g)),
            field.add(field.mul(c, f), field.mul(d, h)),
        ),
        field,
    )


def inverse_matrix(matrix: Sequence[Scalar], field: Field = QQ) -> Matrix:
    a, b, c, d = normalize_matrix(matrix, field)
    return normalize_matrix((d, field.neg(b), field.neg(c), a), field)


def transform(
    sequence: Iterable[Point], matrix: Sequence[Scalar], field: Field = QQ
) -> tuple[Point, ...]:
    matrix = normalize_matrix(matrix, field)
    return tuple(apply_matrix(matrix, x, field) for x in sequence)


def triple_normalizer(
    a: Point, b: Point, c: Point, field: Field = QQ
) -> Matrix:
    """The unique projectivity sending the ordered triple (a,b,c) to (∞,0,1)."""
    a, b, c = (normalize_point(z, field) for z in (a, b, c))
    if len({a, b, c}) != 3:
        raise ValueError("a projective frame must contain three distinct points")
    au, av = homogeneous(a, field)
    bu, bv = homogeneous(b, field)
    ca = determinant(c, a, field)
    cb = determinant(c, b, field)
    return normalize_matrix(
        (
            field.mul(bv, ca),
            field.neg(field.mul(bu, ca)),
            field.mul(av, cb),
            field.neg(field.mul(au, cb)),
        ),
        field,
    )


def cross_ratio(
    x: Point, a: Point, b: Point, c: Point, field: Field = QQ
) -> Point:
    """Return det(x,b)det(c,a)/(det(x,a)det(c,b)), including ∞.

    At a,b,c the value is respectively infinity, 0,1.  If x is distinct
    from all frame points, the result is a finite scalar different from
    0 and 1.  Unlike a formula on affine coordinates, this routine remains
    valid when one or more inputs is infinity.
    """
    return apply_matrix(triple_normalizer(a, b, c, field), x, field)


def _normalize_state(state: Sequence[Point], field: Field) -> State:
    result = tuple(normalize_point(x, field) for x in state)
    if len(result) > 3 or len(set(result)) != len(result):
        raise ValueError("state must be a list of at most three distinct points")
    return result


def step(
    state: Sequence[Point], x: Point, field: Field = QQ
) -> tuple[Token, State]:
    """Emit one token, then move x to the front of the distinct-value cache."""
    state = _normalize_state(state, field)
    x = normalize_point(x, field)
    if x in state:
        token: Token = ("R", state.index(x))
    elif len(state) < 3:
        token = ("N",)
    else:
        z = cross_ratio(x, state[0], state[1], state[2], field)
        if z is None or z == field.scalar(0) or z == field.scalar(1):
            raise AssertionError("a fresh point cannot have a degenerate frame coordinate")
        token = ("C", z)
    return token, (x,) + tuple(y for y in state if y != x)[:2]


def encode_with_state(
    sequence: Iterable[Point], field: Field = QQ, initial: Sequence[Point] = ()
) -> tuple[tuple[Token, ...], State]:
    state = _normalize_state(initial, field)
    tokens: list[Token] = []
    for x in sequence:
        token, state = step(state, x, field)
        tokens.append(token)
    return tuple(tokens), state


def encode(
    sequence: Iterable[Point], field: Field = QQ, initial: Sequence[Point] = ()
) -> tuple[Token, ...]:
    return encode_with_state(sequence, field, initial)[0]


def first_distinct(
    sequence: Iterable[Point], limit: int = 3, field: Field = QQ
) -> tuple[Point, ...]:
    if limit < 0:
        raise ValueError("limit must be nonnegative")
    answer: list[Point] = []
    if limit == 0:
        return ()
    for x in sequence:
        x = normalize_point(x, field)
        if x not in answer:
            answer.append(x)
            if len(answer) == limit:
                break
    return tuple(answer)


def seam_positions(
    sequence: Iterable[Point], limit: int = 3, field: Field = QQ
) -> tuple[int, ...]:
    """Offsets of first appearances of the first ``limit`` distinct values."""
    if limit < 0:
        raise ValueError("limit must be nonnegative")
    answer: list[int] = []
    seen: list[Point] = []
    if limit == 0:
        return ()
    for i, x in enumerate(sequence):
        x = normalize_point(x, field)
        if x not in seen:
            seen.append(x)
            answer.append(i)
            if len(seen) == limit:
                break
    return tuple(answer)


def _complete_frame(points: Sequence[Point], field: Field) -> State:
    frame = list(_normalize_state(points, field))
    if len(frame) == 3:
        return tuple(frame)
    for x in (None, field.scalar(0), field.scalar(1)):
        if x not in frame:
            frame.append(x)
        if len(frame) == 3:
            return tuple(frame)
    raise AssertionError("P^1(F) contains at least the three points ∞,0,1")


def frame_map(
    source: Sequence[Point], target: Sequence[Point], field: Field = QQ
) -> Matrix:
    """Choose a projectivity on corresponding distinct frames of size ≤ 3.

    The map is unique whenever the frames have size three.  Smaller
    frames are deterministically completed before taking the unique map.
    """
    source, target = _normalize_state(source, field), _normalize_state(target, field)
    if len(source) != len(target):
        raise ValueError("source and target frames must have equal lengths")
    a = _complete_frame(source, field)
    b = _complete_frame(target, field)
    return compose_matrices(
        inverse_matrix(triple_normalizer(*b, field=field), field),
        triple_normalizer(*a, field=field),
        field,
    )


def witness(
    source: Iterable[Point], target: Iterable[Point], field: Field = QQ
) -> Matrix | None:
    """Construct a projective equivalence witness, using no token encoder."""
    source = tuple(normalize_point(x, field) for x in source)
    target = tuple(normalize_point(x, field) for x in target)
    if len(source) != len(target):
        return None
    source_frame: list[Point] = []
    target_frame: list[Point] = []
    for x, y in zip(source, target):
        if x in source_frame:
            if target_frame[source_frame.index(x)] != y:
                return None
        elif len(source_frame) < 3:
            if y in target_frame:
                return None
            source_frame.append(x)
            target_frame.append(y)
    matrix = frame_map(source_frame, target_frame, field)
    if all(apply_matrix(matrix, x, field) == y for x, y in zip(source, target)):
        return matrix
    return None


def equivalent(
    source: Iterable[Point], target: Iterable[Point], field: Field = QQ
) -> bool:
    return witness(source, target, field) is not None


def naive_lcp(
    source: Iterable[Point], target: Iterable[Point], field: Field = QQ
) -> int:
    """Independent linear-time projective-prefix oracle in field operations.

    Before three distinct source values appear, consistency of the partial
    injective correspondence is sufficient.  Thereafter one fixed matrix
    must explain every point.  This tests projective equivalence of the
    entire prefix, not independently chosen transforms at each position.
    """
    source_frame: list[Point] = []
    target_frame: list[Point] = []
    matrix: Matrix | None = None
    matched = 0
    for x, y in zip(source, target):
        x, y = normalize_point(x, field), normalize_point(y, field)
        if matrix is not None:
            if apply_matrix(matrix, x, field) != y:
                return matched
        elif x in source_frame:
            if target_frame[source_frame.index(x)] != y:
                return matched
        else:
            if y in target_frame:
                return matched
            source_frame.append(x)
            target_frame.append(y)
            if len(source_frame) == 3:
                matrix = frame_map(source_frame, target_frame, field)
        matched += 1
    return matched


def all_points(field: PrimeField) -> tuple[Point, ...]:
    return (None,) + tuple(range(field.p))


def enumerate_pgl2(field: PrimeField) -> Iterator[Matrix]:
    """Enumerate PGL_2(F_p) exactly for small fields, without a group library."""
    seen: set[Matrix] = set()
    for entries in product(range(field.p), repeat=4):
        try:
            matrix = normalize_matrix(entries, field)
        except ValueError:
            continue
        if matrix not in seen:
            seen.add(matrix)
            yield matrix


def brute_force_equivalent(
    source: Sequence[Point], target: Sequence[Point], field: PrimeField
) -> bool:
    """Independent small-field oracle: try every projective transformation."""
    source = tuple(normalize_point(x, field) for x in source)
    target = tuple(normalize_point(x, field) for x in target)
    if len(source) != len(target):
        return False
    return any(transform(source, matrix, field) == target for matrix in enumerate_pgl2(field))


if __name__ == "__main__":
    example = (None, 0, 1, 2, 0, 3, 2)
    matrix = (2, 1, 1, 1)
    changed = transform(example, matrix)
    print("source:", example)
    print("image:", changed)
    print("code:", encode(example))
    print("codes equal:", encode(example) == encode(changed))
    print("witness:", witness(example, changed))
