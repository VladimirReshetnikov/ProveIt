"""Finite jet algebra for persistent catenable sequences.

An element has q+1 channels, numbered 0,...,q.  A tag is

    y_a = sum_{b=0}^a A[a,b](P) x_b + p_a(i),

where P is the inclusive prefix-sum operator local to the acted sequence,
deg A[a,b] <= a-b, and deg p_a <= a.  Polynomial drifts use the integer
binomial basis b_t(i) = binomial(i+t,t), for which P b_t = b_{t+1}.

The grading makes this family closed under any number of compositions.
It does not permit repeatedly replacing one scalar channel by its own
prefix sums.  A positive-order scan must move to a higher channel.

All values are exact integers, or residues modulo an optional integer >= 2.
No division in the coefficient ring is used.  Python integer bit costs are
not constant; the paper's fixed-q bounds count scalar arithmetic operations.
"""

from __future__ import annotations

from dataclasses import dataclass
from math import comb
from typing import Iterable, Sequence


@dataclass(frozen=True, slots=True)
class Tag:
    """A[a][b][k] is the coefficient of P**k; p[a][t] multiplies b_t."""

    A: tuple[tuple[tuple[int, ...], ...], ...]
    p: tuple[tuple[int, ...], ...]


@dataclass(frozen=True, slots=True)
class Summary:
    """jets[a][r-1] = (P**r x_a)[length-1], 1 <= r <= q-a+1.

    The empty sequence has zero jets.  Both the length and every jet are
    immutable, so summaries may safely be shared by historical versions.
    """

    length: int
    jets: tuple[tuple[int, ...], ...]


class JetActions:
    """Policy implementing the contextual-action interface of CascadeSeq.

    Dense naive costs, with Q=q+1:
      tag storage O(Q**3), summary storage O(Q**2);
      combine O(Q**3), apply_summary/restrict O(Q**4);
      compose/reverse_tag O(Q**5).
    These bounds are independent of sequence length and update history.
    Pass element(values) to rope constructors and point setters: it returns
    a validated immutable tuple with canonical residues.  The generic rope
    deliberately stores the user's element unchanged.
    """

    def __init__(self, q: int, modulus: int | None = None):
        if not isinstance(q, int) or isinstance(q, bool) or q < 0:
            raise ValueError("q must be a nonnegative integer")
        if modulus is not None and (
            not isinstance(modulus, int)
            or isinstance(modulus, bool)
            or modulus < 2
        ):
            raise ValueError("modulus must be None or an integer at least 2")
        self.q = q
        self.modulus = modulus
        A = self._zero_A()
        for a in range(q + 1):
            A[a][a][0] = 1
        self._identity = self._freeze(A, self._zero_p())
        self._empty = Summary(0, tuple((0,) * (q - a + 1) for a in range(q + 1)))

    def _norm(self, value: int) -> int:
        return value if self.modulus is None else value % self.modulus

    def _zero_A(self) -> list[list[list[int]]]:
        return [[[0] * (a - b + 1) for b in range(a + 1)] for a in range(self.q + 1)]

    def _zero_p(self) -> list[list[int]]:
        return [[0] * (a + 1) for a in range(self.q + 1)]

    def _freeze(self, A: Sequence[Sequence[Sequence[int]]], p: Sequence[Sequence[int]]) -> Tag:
        return Tag(
            tuple(tuple(tuple(self._norm(c) for c in poly) for poly in row) for row in A),
            tuple(tuple(self._norm(c) for c in row) for row in p),
        )

    def _validate_tag(self, tag: Tag) -> None:
        if len(tag.A) != self.q + 1 or len(tag.p) != self.q + 1:
            raise ValueError("tag channel count does not match policy")
        for a in range(self.q + 1):
            if len(tag.A[a]) != a + 1 or len(tag.p[a]) != a + 1:
                raise ValueError("tag must have the graded triangular shape")
            for b in range(a + 1):
                if len(tag.A[a][b]) != a - b + 1:
                    raise ValueError("tag polynomial exceeds the grading")

    def make_tag(
        self,
        A: Sequence[Sequence[Sequence[int]]] | None = None,
        p: Sequence[Sequence[int]] | None = None,
    ) -> Tag:
        """Create a canonical tag; omitted A means identity, omitted p zero."""
        candidate = self._freeze(
            self._identity.A if A is None else A,
            self._zero_p() if p is None else p,
        )
        self._validate_tag(candidate)
        return candidate

    def identity_tag(self) -> Tag:
        return self._identity

    def is_identity(self, tag: Tag) -> bool:
        return tag == self._identity

    def empty_summary(self) -> Summary:
        return self._empty

    def element(self, values: Iterable[int]) -> tuple[int, ...]:
        """Validate and freeze one element; reduce residues when configured."""
        result = tuple(values)
        if len(result) != self.q + 1:
            raise ValueError("an element must have q+1 channels")
        if any(not isinstance(value, int) for value in result):
            raise TypeError("channels must be integers")
        return tuple(self._norm(value) for value in result)

    def leaf_summary(self, value: Sequence[int]) -> Summary:
        if len(value) != self.q + 1:
            raise ValueError("an element must have q+1 channels")
        return Summary(
            1, tuple((self._norm(value[a]),) * (self.q - a + 1) for a in range(self.q + 1))
        )

    @staticmethod
    def _shift_coefficient(length: int, degree: int) -> int:
        """Coefficient binom(length+degree-1, degree), including length=0."""
        if degree == 0:
            return 1
        return comb(length + degree - 1, degree) if length else 0

    def combine(self, left: Summary, right: Summary) -> Summary:
        """Summarize concatenation, transporting each left endpoint jet.

        Q_r(LR) = Q_r(R) + sum_{s=1}^r binom(|R|+r-s-1,r-s) Q_s(L).
        """
        if left.length == 0:
            return right
        if right.length == 0:
            return left
        rows = []
        for a in range(self.q + 1):
            row = []
            for r in range(1, self.q - a + 2):
                value = right.jets[a][r - 1]
                for s in range(1, r + 1):
                    value += self._shift_coefficient(right.length, r - s) * left.jets[a][s - 1]
                row.append(self._norm(value))
            rows.append(tuple(row))
        return Summary(left.length + right.length, tuple(rows))

    def apply_summary(self, tag: Tag, summary: Summary) -> Summary:
        """Apply a tag using only the finite jets and the length.

        P**r(A_ab(P)x_b) needs jets through r+k.  The bound
        r+k <= q-a+1+a-b = q-b+1 proves those jets are stored.
        """
        if summary.length == 0:
            return self._empty
        rows = []
        n = summary.length
        for a in range(self.q + 1):
            row = []
            for r in range(1, self.q - a + 2):
                value = 0
                for b in range(a + 1):
                    for k, coefficient in enumerate(tag.A[a][b]):
                        value += coefficient * summary.jets[b][r + k - 1]
                for t, coefficient in enumerate(tag.p[a]):
                    value += coefficient * comb(n + t + r - 1, t + r)
                row.append(self._norm(value))
            rows.append(tuple(row))
        return Summary(n, tuple(rows))

    def apply_value(self, tag: Tag, value: Sequence[int]) -> tuple[int, ...]:
        """Act on a single-element sequence, whose local index is zero."""
        if len(value) != self.q + 1:
            raise ValueError("an element must have q+1 channels")
        return tuple(
            self._norm(
                sum(sum(tag.A[a][b]) * value[b] for b in range(a + 1)) + sum(tag.p[a])
            )
            for a in range(self.q + 1)
        )

    def compose(self, new: Tag, old: Tag, length: int) -> Tag:
        """Return new after old, without a history-dependent expression chain.

        (B(P),q) after (A(P),p) is (B(P)A(P), B(P)p+q).
        Multiplication of coefficients and drifts respects the grading.
        length belongs to the generic interface; this composition is uniform
        across all lengths, including zero.
        """
        if length < 0:
            raise ValueError("length cannot be negative")
        if self.is_identity(new):
            return old
        if self.is_identity(old):
            return new
        A = self._zero_A()
        p = [list(row) for row in new.p]
        for a in range(self.q + 1):
            for b in range(a + 1):
                for k, coefficient in enumerate(new.A[a][b]):
                    if not coefficient:
                        continue
                    for c in range(b + 1):
                        for ell, other in enumerate(old.A[b][c]):
                            A[a][c][k + ell] += coefficient * other
                    for t, other in enumerate(old.p[b]):
                        p[a][k + t] += coefficient * other
        return self._freeze(A, p)

    def restrict(self, tag: Tag, left: Summary, right: Summary) -> tuple[Tag, Tag]:
        """Restrict a tag to the ORIGINAL children of a concatenation.

        The left tag is unchanged.  The right tag is translated by |L|,
        with carry polynomial sum_{r=1}^k b_{k-r}(i) Q_r(L) for P**k.
        Input summaries must be from before this tag acts, even when the
        coefficient matrix is singular; no inverse is used.
        """
        del right  # Its length is unnecessary for a left-to-right causal tag.
        p = self._zero_p()
        m = left.length
        for a in range(self.q + 1):
            for t, coefficient in enumerate(tag.p[a]):
                for j in range(t + 1):
                    p[a][j] += coefficient * self._shift_coefficient(m, t - j)
            for b in range(a + 1):
                for k in range(1, a - b + 1):
                    coefficient = tag.A[a][b][k]
                    for r in range(1, k + 1):
                        p[a][k - r] += coefficient * left.jets[b][r - 1]
        return tag, self._freeze(tag.A, p)

    def reverse_summary(self, summary: Summary) -> Summary:
        """Compute jets of the reversed sequence from its forward jets."""
        if summary.length == 0:
            return self._empty
        n = summary.length
        rows = []
        for a in range(self.q + 1):
            row = []
            for r in range(1, self.q - a + 2):
                value = sum(
                    (-1) ** (s - 1) * comb(n + r - 1, r - s) * summary.jets[a][s - 1]
                    for s in range(1, r + 1)
                )
                row.append(self._norm(value))
            rows.append(tuple(row))
        return Summary(n, tuple(rows))

    def reverse_tag(self, tag: Tag, original_input_summary: Summary) -> Tag:
        """Return T' satisfying reverse(T(X)) = T'(reverse(X)).

        This uses the ORIGINAL input jets, not T(X)'s jets.  The key identity

          R P**k X = (I-P)**k R X
                     + sum_{r=1}^k (-1)**(k-r) binom(i,k-r) Q_r(X)

        turns reversal into another graded polynomial tag.  The correction
        permits singular matrices and resets, and needs no input recovery.
        """
        A = self._zero_A()
        p = self._zero_p()
        n = original_input_summary.length
        for a in range(self.q + 1):
            # b_t(n-1-i) = sum_j (-1)^j binom(n+t,t-j) b_j(i).
            for t, coefficient in enumerate(tag.p[a]):
                for j in range(t + 1):
                    p[a][j] += coefficient * (-1) ** j * comb(n + t, t - j)
            for b in range(a + 1):
                for k, coefficient in enumerate(tag.A[a][b]):
                    # P is conjugated to I-P, plus its boundary polynomial.
                    for ell in range(k + 1):
                        A[a][b][ell] += coefficient * (-1) ** ell * comb(k, ell)
                    for r in range(1, k + 1):
                        d = k - r
                        for j in range(d + 1):
                            p[a][j] += (
                                coefficient
                                * (-1) ** j
                                * comb(d, j)
                                * original_input_summary.jets[b][r - 1]
                            )
        return self._freeze(A, p)

    def scan_shear(self, dst: int, src: int, order: int = 1, scale: int = 1) -> Tag:
        """Return x_dst <- x_dst + scale * P**order(x_src)."""
        if not (0 <= src < dst <= self.q and 1 <= order <= dst - src):
            raise ValueError("a positive-order scan requires src < dst and order <= dst-src")
        A = [[list(poly) for poly in row] for row in self._identity.A]
        A[dst][src][order] += scale
        return self._freeze(A, self._zero_p())

    def prefix_shear(self, dst: int, src: int, scale: int = 1) -> Tag:
        return self.scan_shear(dst, src, 1, scale)

    def replace_with_scan(self, dst: int, src: int, order: int = 1, scale: int = 1) -> Tag:
        """Replace a destination channel by a permitted scan (singular tag)."""
        if not (0 <= src <= dst <= self.q and 0 <= order <= dst - src):
            raise ValueError("scan order must respect the channel grading")
        A = [[list(poly) for poly in row] for row in self._identity.A]
        A[dst] = [[0] * (dst - b + 1) for b in range(dst + 1)]
        A[dst][src][order] = scale
        return self._freeze(A, self._zero_p())

    def pointwise(self, matrix: Sequence[Sequence[int]], bias: Sequence[int] | None = None) -> Tag:
        """Create a lower-triangular pointwise affine transformation."""
        if len(matrix) != self.q + 1 or any(len(row) != self.q + 1 for row in matrix):
            raise ValueError("matrix must have q+1 rows and columns")
        if any(matrix[a][b] != 0 for a in range(self.q + 1) for b in range(a + 1, self.q + 1)):
            raise ValueError("pointwise matrix must be lower triangular")
        if bias is not None and len(bias) != self.q + 1:
            raise ValueError("bias must have q+1 entries")
        A = self._zero_A()
        p = self._zero_p()
        for a in range(self.q + 1):
            for b in range(a + 1):
                A[a][b][0] = matrix[a][b]
            if bias is not None:
                p[a][0] = bias[a]
        return self._freeze(A, p)

    def polynomial_drift(self, channel: int, coefficients: Iterable[int]) -> Tag:
        """Add sum_t coefficients[t] * binom(i+t,t) to one channel."""
        values = tuple(coefficients)
        if not (0 <= channel <= self.q) or len(values) > channel + 1:
            raise ValueError("drift degree must not exceed the channel number")
        p = self._zero_p()
        p[channel][: len(values)] = values
        return self._freeze(self._identity.A, p)


__all__ = ["JetActions", "Summary", "Tag"]
