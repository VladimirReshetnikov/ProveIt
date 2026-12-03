"""Exact reference for coefficient-function queries after a batch of root changes.

Field elements are integers modulo a caller-supplied prime. Polynomial lists have
coefficients in ascending degree. Arithmetic is schoolbook, so the implementation
illustrates the identities and does not claim fast polynomial-arithmetic timings.
"""

from collections import Counter
from collections.abc import Iterable, Mapping, Sequence


def _trim(poly: list[int]) -> list[int]:
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def _multiply(left: Sequence[int], right: Sequence[int], p: int) -> list[int]:
    if not left or not right:
        return []
    product = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            product[i + j] += a * b
    return _trim([value % p for value in product])


def _root_product(roots: Iterable[int], p: int) -> list[int]:
    product = [1]
    for root in roots:
        product = _multiply(product, [-root, 1], p)
    return product


def _divmod_monic(poly: Sequence[int], divisor: Sequence[int], p: int):
    """Return the polynomial quotient and remainder for a monic divisor."""
    remainder = list(poly)
    quotient = [0] * max(0, len(remainder) - len(divisor) + 1)
    for i in reversed(range(len(quotient))):
        coefficient = remainder[i + len(divisor) - 1]
        quotient[i] = coefficient
        for j, value in enumerate(divisor):
            remainder[i + j] = (remainder[i + j] - coefficient * value) % p
    return _trim(quotient), _trim(remainder[:len(divisor) - 1])


def _local_jet(poly: Sequence[int], root: int, order: int, p: int) -> list[int]:
    """Coefficients of poly(root + y) modulo y**order, including zero padding."""
    local = [0] * order
    for coefficient in reversed(poly):
        for j in range(order - 1, 0, -1):
            local[j] = (root * local[j] + local[j - 1]) % p
        local[0] = (root * local[0] + coefficient) % p
    return local


def _from_local(local: Sequence[int], root: int, p: int) -> list[int]:
    """Express local(x - root) in the ordinary monomial basis."""
    poly = []
    for coefficient in reversed(local):
        poly = _multiply(poly, [-root, 1], p)
        if poly:
            poly[0] = (poly[0] + coefficient) % p
        elif coefficient:
            poly = [coefficient]
    return _trim(poly)


def _local_quotient(numerator: Sequence[int], denominator: Sequence[int], p: int):
    """Divide truncated series of equal length and invertible constant term."""
    inv_constant = pow(denominator[0], -1, p)
    quotient = []
    for i, value in enumerate(numerator):
        convolution = sum(denominator[i - j] * q for j, q in enumerate(quotient))
        quotient.append((value - convolution) * inv_constant % p)
    return quotient


def _evaluate(poly: Sequence[int], x: int, p: int) -> int:
    value = 0
    for coefficient in reversed(poly):
        value = (value * x + coefficient) % p
    return value


def _patch_items(patch, length: int, prime: int):
    pairs = patch.items() if isinstance(patch, Mapping) else patch
    items = []
    seen = set()
    for position, value in pairs:
        if not isinstance(position, int) or not 0 <= position < length:
            raise IndexError("root position out of range")
        if position in seen:
            raise ValueError("each root position may occur at most once")
        seen.add(position)
        items.append((position, value % prime))
    return items

def _reconstruct(jets, multiplicities, p: int):
    """Incremental polynomial CRT for the requested prefixes of stored jets."""
    residue, modulus = [], [1]
    for root, order in multiplicities.items():
        current = _local_jet(residue, root, order, p)
        target = jets[root][:order]
        difference = [(a - b) % p for a, b in zip(target, current)]
        local_modulus = _local_jet(modulus, root, order, p)
        correction = _local_quotient(difference, local_modulus, p)
        # This addition preserves all preceding residues and installs the new jet.
        addend = _multiply(modulus, _from_local(correction, root, p), p)
        residue.extend([0] * max(0, len(addend) - len(residue)))
        for j, value in enumerate(addend):
            residue[j] = (residue[j] + value) % p
        modulus = _multiply(modulus, _root_product([root] * order, p), p)
    return _trim(residue), modulus


class CoefficientIndex:
    """An immutable base data set over F_p, with arbitrary independent patch queries.

    ``weights[j]`` is the weight on the coefficient of x**j. Supply exactly
    n+1 weights for n base roots. A patch maps distinct zero-based positions
    to absolute replacement roots. Positions whose value stays equal may be
    included, e.g. to request their derivatives. Queries leave the base intact.
    The caller must supply a prime modulus. Python 3.10 or newer is supported.
    """

    def __init__(self, roots: Sequence[int], weights: Sequence[int], prime: int):
        if prime < 2:
            raise ValueError("the modulus must be prime")
        if len(weights) != len(roots) + 1:
            raise ValueError("supply exactly one weight for every degree 0 through n")
        self._p = prime
        self._roots = tuple(root % prime for root in roots)
        polynomial = _root_product(self._roots, prime)
        self.base_value = sum(a * w for a, w in zip(polynomial, weights)) % prime
        # H = polynomial part of P(x) * sum_j w[j] x**(-j-1).
        n = len(roots)
        kernel = [
            sum(polynomial[i + j + 1] * weights[j] for j in range(n - i)) % prime
            for i in range(n)
        ]
        self._jets = {
            root: _local_jet(kernel, root, order, prime)
            for root, order in Counter(self._roots).items()
        }

    def _compute(self, items):
        if not items:
            return self.base_value, []
        old = Counter(self._roots[position] for position, _ in items)
        kernel_residue, denominator = _reconstruct(self._jets, old, self._p)
        numerator = _root_product((value for _, value in items), self._p)
        quotient, remainder = _divmod_monic(
            _multiply(numerator, kernel_residue, self._p), denominator, self._p
        )
        h = len(items)
        correction = remainder[-1] if len(remainder) == h else 0
        return (self.base_value + correction) % self._p, quotient

    def query(self, patch: Mapping[int, int] | Iterable[tuple[int, int]]) -> int:
        """Return the fixed coefficient functional after applying the given patch."""
        value, _ = self._compute(_patch_items(patch, len(self._roots), self._p))
        return value

    def query_with_gradient(self, patch: Mapping[int, int] | Iterable[tuple[int, int]]):
        """Return the value and a position-indexed partial derivative for each edit."""
        items = _patch_items(patch, len(self._roots), self._p)
        value, quotient = self._compute(items)
        gradients = {
            position: -_evaluate(quotient, new_root, self._p) % self._p
            for position, new_root in items
        }
        return value, gradients
