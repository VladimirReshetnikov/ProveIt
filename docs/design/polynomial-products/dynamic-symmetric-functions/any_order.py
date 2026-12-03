"""Strided checkpoints for arbitrary product-coefficient queries over a prime field.

The public patch format is the same as in coefficient_index.py. This reference
uses schoolbook arithmetic and a synchronous epoch rebuild.
"""

from collections import Counter
from collections.abc import Iterable, Mapping, Sequence

from coefficient_index import (
    _divmod_monic,
    _evaluate,
    _local_jet,
    _local_quotient,
    _multiply,
    _patch_items,
    _reconstruct,
    _root_product,
)


class StridedCheckpoint:
    """Immutable index for a base list of roots, with coefficient order chosen at query time."""

    def __init__(self, roots: Sequence[int], stride: int, prime: int):
        if not isinstance(stride, int) or stride <= 0:
            raise ValueError("stride must be a positive integer")
        if prime < 2:
            raise ValueError("the caller must supply a prime modulus")
        self.prime = prime
        self.stride = stride
        self.roots = tuple(root % prime for root in roots)
        self.coefficients = tuple(_root_product(self.roots, prime))
        self._prefix = []
        total = 0
        for coefficient in self.coefficients:
            total = (total + coefficient) % prime
            self._prefix.append(total)
        multiplicities = Counter(self.roots)
        self._at_one = _local_jet(self.coefficients, 1, multiplicities[1] + 1, prime)
        n = len(self.roots)
        grid = set(range(0, n + 1, stride))
        grid.add(n)
        self._jets = {}
        for j in sorted(grid):
            kernel = self.coefficients[j + 1:]
            self._jets[j] = {
                root: _local_jet(kernel, root, order + int(root == 1), prime)
                for root, order in multiplicities.items()
            }

    def coefficient(
        self, order: int, patch: Mapping[int, int] | Iterable[tuple[int, int]] = ()
    ) -> int:
        """Return [x**order] of the product with the given slots replaced."""
        n = len(self.roots)
        if not isinstance(order, int) or not 0 <= order <= n:
            raise IndexError("coefficient order out of range")
        p = self.prime
        items = _patch_items(patch, n, p)
        if not items or order == n:
            return self.coefficients[order]
        _, _, remainder = self._residue_data(order, items)
        h = len(items)
        correction = remainder[h - 1] if len(remainder) == h else 0
        return (self.coefficients[order] + correction) % p

    def _residue_data(self, order, items):
        p = self.prime
        old = Counter(self.roots[position] for position, _ in items)
        j = min(len(self.roots), ((order + self.stride - 1) // self.stride) * self.stride)
        grid_residue, denominator = _reconstruct(self._jets[j], old, p)
        # H_order = sum_{t=order+1}^j P_t x^(t-order-1) + x^(j-order) H_j.
        # Keeping the zero entries in the low coefficients is necessary.
        lifted = list(self.coefficients[order + 1:j + 1]) + grid_residue
        _, kernel = _divmod_monic(lifted, denominator, p)
        numerator = _root_product((value for _, value in items), p)
        _, remainder = _divmod_monic(_multiply(kernel, numerator, p), denominator, p)
        return numerator, denominator, remainder

    def window(
        self, low: int, high: int, patch: Mapping[int, int] | Iterable[tuple[int, int]] = ()
    ) -> list[int]:
        """Return coefficients in ascending degree from low through high, inclusive."""
        n = len(self.roots)
        if not isinstance(low, int) or not isinstance(high, int) or not 0 <= low <= high <= n:
            raise IndexError("invalid coefficient window")
        p = self.prime
        items = _patch_items(patch, n, p)
        if not items:
            return list(self.coefficients[low:high + 1])
        numerator, denominator, remainder = self._residue_data(high, items)
        h = len(items)
        width = high - low + 1

        # Reversals of A, B and R are all taken relative to the same degree h.
        # The extra t in tail places P_high at degree one in the series variable.
        tail = [0] + list(reversed(self.coefficients[low:high + 1]))
        top = _multiply(tail, numerator[::-1], p)
        rhs = (top + [0] * (width + 1))[:width + 1]
        for degree, value in enumerate(remainder):
            if h - degree <= width:
                rhs[h - degree] = (rhs[h - degree] + value) % p
        bottom = (denominator[::-1] + [0] * (width + 1))[:width + 1]
        series = _local_quotient(rhs, bottom, p)
        return series[1:][::-1]

    def prefix_sum(
        self, order: int, patch: Mapping[int, int] | Iterable[tuple[int, int]] = ()
    ) -> int:
        """Return the sum of patched coefficients of degrees zero through order."""
        n = len(self.roots)
        if not isinstance(order, int) or not 0 <= order <= n:
            raise IndexError("coefficient order out of range")
        p = self.prime
        items = _patch_items(patch, n, p)
        if not items:
            return self._prefix[order]
        a, b, rem = self._residue_data(order, items)
        e = sum(self.roots[slot] == 1 for slot, _ in items)
        if e == 0:
            total = _evaluate(a, 1, p) * self._prefix[order] + _evaluate(rem, 1, p)
            return total * pow(_evaluate(b, 1, p), -1, p) % p

        # Both numerator and denominator in ((P-H_order)A + R)/B vanish
        # to at least order e at x=1. Divide their degree-e Hasse coefficients.
        j = min(n, ((order + self.stride - 1) // self.stride) * self.stride)
        short = _local_jet(self.coefficients[order + 1:j + 1], 1, e + 1, p)
        power = _local_jet([0] * (j - order) + [1], 1, e + 1, p)
        scaled = _multiply(power, self._jets[j][1][:e + 1], p)
        scaled.extend([0] * max(0, e + 1 - len(scaled)))
        diff = [(self._at_one[i] - short[i] - scaled[i]) % p for i in range(e + 1)]
        a_jet = _local_jet(a, 1, e + 1, p)
        coeff = sum(diff[i] * a_jet[e - i] for i in range(e + 1))
        coeff += _local_jet(rem, 1, e + 1, p)[e]
        return coeff * pow(_local_jet(b, 1, e + 1, p)[e], -1, p) % p


class EpochIndex:
    """Mutable current view with a strided checkpoint and absolute pending assignments.

    After epoch_size effective changes the current roots become a fresh base.
    A no-op edit does not advance the epoch, and restoring a base value removes
    that slot from the pending patch. The rebuilding call pays the full
    preprocessing cost. Fixed immutable checkpoints may separately be retained.
    """

    def __init__(self, roots: Sequence[int], stride: int, epoch_size: int, prime: int):
        if not isinstance(epoch_size, int) or epoch_size <= 0:
            raise ValueError("epoch_size must be a positive integer")
        self._base = StridedCheckpoint(roots, stride, prime)
        self._pending: dict[int, int] = {}
        self._epoch_size = epoch_size
        self._age = 0

    def replace(self, position: int, new_root: int) -> None:
        """Replace one current factor x-old by x-new_root."""
        base = self._base
        if not isinstance(position, int) or not 0 <= position < len(base.roots):
            raise IndexError("root position out of range")
        value = new_root % base.prime
        original = base.roots[position]
        if self._pending.get(position, original) == value:
            return
        if value == original:
            del self._pending[position]
        else:
            self._pending[position] = value
        self._age += 1
        if self._age == self._epoch_size:
            roots = list(base.roots)
            for slot, root in self._pending.items():
                roots[slot] = root
            self._base = StridedCheckpoint(roots, base.stride, base.prime)
            self._pending.clear()
            self._age = 0

    def coefficient(self, order: int) -> int:
        """Answer a current-version coefficient query of any degree from zero to n."""
        return self._base.coefficient(order, self._pending)

    def window(self, low: int, high: int) -> list[int]:
        """Return the current coefficients for all degrees in the inclusive window."""
        return self._base.window(low, high, self._pending)

    def prefix_sum(self, order: int) -> int:
        """Return the current sum of coefficients of degrees zero through order."""
        return self._base.prefix_sum(order, self._pending)
