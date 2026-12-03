#!/usr/bin/env python3
"""Exact sign sums for q = Q + A*B*C over F_2; Python standard library only.

This computes a Boolean weight from supplied coefficients. It does not compute
elliptic-curve ranks or test the arithmetic minimal-constituent hypothesis.
Indices are zero-based. All polynomial operations are in F_2[x]/(x_i^2-x_i).
"""
from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path


def bits(mask: int):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def parity(mask: int) -> int:
    return mask.bit_count() & 1


@dataclass(frozen=True)
class Quadratic:
    n: int
    constant: int
    linear: int
    rows: tuple[int, ...]  # symmetric, diagonal zero

    @staticmethod
    def from_terms(n, constant=0, linear=(), quadratic=()):
        if not isinstance(n, int) or n < 0:
            raise ValueError('variables must be a nonnegative integer')
        if constant not in (0, 1):
            raise ValueError('constant must be 0 or 1')
        lin, rows = 0, [0] * n
        for i in linear:
            if not isinstance(i, int) or not 0 <= i < n:
                raise ValueError('linear index outside variable range')
            lin ^= 1 << i
        for i, j in quadratic:
            if not (isinstance(i, int) and isinstance(j, int)
                    and 0 <= i < n and 0 <= j < n):
                raise ValueError('quadratic index outside variable range')
            if i == j:
                lin ^= 1 << i
            else:
                rows[i] ^= 1 << j
                rows[j] ^= 1 << i
        return Quadratic(n, constant, lin, tuple(rows))

    def value(self, x: int) -> int:
        result = self.constant ^ parity(self.linear & x)
        for i in bits(x):
            result ^= parity(self.rows[i] & x & ~((1 << (i + 1)) - 1))
        return result

    def bilinear_image(self, x: int) -> int:
        result = 0
        for i in bits(x):
            result ^= self.rows[i]
        return result

    def restrict(self, base: int, basis: list[int]) -> 'Quadratic':
        """Pull Q back under z -> base + sum_i z_i*basis_i."""
        m, c = len(basis), self.value(base)
        lin, rows = 0, [0] * len(basis)
        for i, v in enumerate(basis):
            lin |= (self.value(base ^ v) ^ c) << i
            bv = self.bilinear_image(v)
            for j in range(i):
                if parity(bv & basis[j]):
                    rows[i] |= 1 << j
                    rows[j] |= 1 << i
        return Quadratic(m, c, lin, tuple(rows))

    def sign_sum(self, trace=False):
        """Sum (-1)^Q exactly, by eliminating paired variables.

        For Q=xy+xL(z)+yM(z)+R(z), sum_{x,y} (-1)^Q=2(-1)^(R+LM).
        An unpaired variable with a nonzero linear term makes the sum zero.
        """
        active, lin, c = (1 << self.n) - 1, self.linear, self.constant
        rows, factor, steps = list(self.rows), 1, []
        while True:
            pair = None
            for i in bits(active):
                neighbors = rows[i] & active
                if neighbors:
                    pair = i, (neighbors & -neighbors).bit_length() - 1
                    break
            if pair is None:
                break
            i, j = pair
            rest = active & ~(1 << i) & ~(1 << j)
            left, right = rows[i] & rest, rows[j] & rest
            ci, cj = (lin >> i) & 1, (lin >> j) & 1
            if trace:
                steps.append({'pair': [i, j], 'left_mask': left,
                              'right_mask': right,
                              'left_constant': ci, 'right_constant': cj})
            c ^= ci & cj
            lin = (lin & rest) ^ (left if cj else 0) ^ (right if ci else 0)
            lin ^= left & right
            for a in bits(left):
                for b in bits(right):
                    if a != b:
                        rows[a] ^= 1 << b
                        rows[b] ^= 1 << a
            active, factor = rest, factor * 2
        result = 0 if lin & active else (-1 if c else 1) * factor * (1 << active.bit_count())
        if trace:
            return result, {'pair_eliminations': steps,
                            'radical_mask': active,
                            'radical_linear_mask': lin & active,
                            'final_constant': c, 'sum': result}
        return result


def affine_fiber(n: int, forms: tuple[int, ...], values: tuple[int, ...]):
    """Return (base, nullspace basis) for the fiber, or None if empty."""
    rows = [[m, b] for m, b in zip(forms, values)]
    pivots, rank = [], 0
    for j in range(n):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][0] >> j & 1), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for i in range(len(rows)):
            if i != rank and (rows[i][0] >> j & 1):
                rows[i][0] ^= rows[rank][0]
                rows[i][1] ^= rows[rank][1]
        pivots.append(j)
        rank += 1
    if any(mask == 0 and val for mask, val in rows):
        return None
    base = sum(rows[i][1] << p for i, p in enumerate(pivots))
    pivot_set, basis = set(pivots), []
    for j in range(n):
        if j not in pivot_set:
            v = 1 << j
            for i, p in enumerate(pivots):
                if rows[i][0] >> j & 1:
                    v |= 1 << p
            basis.append(v)
    return base, basis


def exact_sum(q: Quadratic, forms: tuple[int, int, int], trace=False):
    """At most eight quadratic sums; no enumeration of 2**n inputs."""
    if len(forms) != 3 or any(x < 0 or x >> q.n for x in forms):
        raise ValueError('exactly three valid form bit masks are required')
    total, fibers = 0, []
    for label in range(8):
        values = tuple((label >> j) & 1 for j in range(3))
        fiber = affine_fiber(q.n, forms, values)
        if fiber is None:
            if trace:
                fibers.append({'values': list(values), 'empty': True})
            continue
        base, basis = fiber
        restricted = q.restrict(base, basis)
        if trace:
            inner, cert = restricted.sign_sum(trace=True)
        else:
            inner = restricted.sign_sum()
        sign = -1 if all(values) else 1
        total += sign * inner
        if trace:
            fibers.append({'values': list(values), 'base': base, 'basis': basis,
                           'product_sign': sign, 'quadratic_certificate': cert})
    if trace:
        return total, fibers
    return total


def value(q, forms, x):
    return q.value(x) ^ (parity(forms[0] & x) & parity(forms[1] & x) & parity(forms[2] & x))


def biases(r: int) -> list[Fraction]:
    if r < 0:
        raise ValueError('r must be nonnegative')
    if r < 3:
        return sorted({Fraction(1) - Fraction(2 * w, 1 << r) for w in range((1 << r) + 1)})
    h = (r + 1) // 2
    result = {Fraction(0), Fraction(1), Fraction(-1)}
    for k in range(1, h + 1):
        result.update((Fraction(1, 1 << k), Fraction(-1, 1 << k)))
    for k in range(2, h + 1):
        result.update((Fraction(3, 1 << k), Fraction(-3, 1 << k)))
    return sorted(result)


def spectrum(r: int) -> list[int]:
    ranks = [Fraction(1 << r, 2) * (1 - b) for b in biases(r)]
    assert all(x.denominator == 1 for x in ranks)
    return sorted(int(x) for x in ranks)


def translate(q: Quadratic, forms: tuple[int, int, int], t: int):
    """Preserve homogeneous forms, absorb translation into the quadratic."""
    if t < 0 or t >> q.n:
        raise ValueError('translation vector outside variable range')
    shifted = q.restrict(t, [1 << i for i in range(q.n)])
    c, lin, rows = shifted.constant, shifted.linear, list(shifted.rows)
    av, bv, cv = [parity(a & t) for a in forms]
    c ^= av & bv & cv
    for scalar, mask in ((av & bv, forms[2]), (av & cv, forms[1]), (bv & cv, forms[0])):
        if scalar:
            lin ^= mask
    for scalar, left, right in ((av, forms[1], forms[2]),
                                (bv, forms[0], forms[2]),
                                (cv, forms[0], forms[1])):
        if scalar:
            lin ^= left & right
            for i in bits(left):
                for j in bits(right):
                    if i != j:
                        rows[i] ^= 1 << j
                        rows[j] ^= 1 << i
    return Quadratic(q.n, c, lin, tuple(rows)), forms


def witness(r: int, bias: Fraction, base_rank=None):
    """Canonical example for every listed bias (r>=3)."""
    if r < 3 or bias not in biases(r):
        raise ValueError('witness needs r>=3 and a listed bias')
    constant, linear, pairs, forms = int(bias < 0), [], [], (0, 0, 0)
    mag = abs(bias)
    if mag == 0:
        constant, linear = 0, [0]
    elif mag == 1:
        pass
    elif mag == Fraction(1, 2):
        pairs = [(0, 1)]
    else:
        k = mag.denominator.bit_length() - 1
        assert mag.denominator == 1 << k and mag.numerator in (1, 3)
        forms = (1, 2, 4)
        linear = [0] if mag.numerator == 1 else []
        pairs = [(3 + 2 * j, 4 + 2 * j) for j in range(k - 2)]
    q = Quadratic.from_terms(r, constant, linear, pairs)
    if base_rank is not None:
        if base_rank not in (0, 1):
            raise ValueError('base_rank must be 0 or 1')
        if value(q, forms, 0) != base_rank:
            t = next((t for t in range(8) if value(q, forms, t) == base_rank), None)
            if t is None:
                raise ValueError('constant pattern has the opposite base rank')
            q, forms = translate(q, forms, t)
    return q, forms


def encode(q, forms):
    return {'variables': q.n, 'constant': q.constant,
            'linear': list(bits(q.linear)),
            'quadratic': [[i, j] for i in range(q.n) for j in bits(q.rows[i]) if i < j],
            'forms': [list(bits(mask)) for mask in forms]}


def decode(data):
    q = Quadratic.from_terms(data['variables'], data.get('constant', 0),
                             data.get('linear', []), data.get('quadratic', []))
    fs = data.get('forms', [[], [], []])
    if len(fs) != 3:
        raise ValueError('forms must have three entries')
    masks = []
    for f in fs:
        mask = 0
        for i in f:
            if not isinstance(i, int) or not 0 <= i < q.n:
                raise ValueError('form index outside variable range')
            mask ^= 1 << i
        masks.append(mask)
    return q, tuple(masks)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, help='coefficient JSON to count')
    parser.add_argument('--spectrum', type=int, help='print all permitted total ranks')
    parser.add_argument('--certificate', action='store_true')
    args = parser.parse_args()
    if args.input is not None:
        q, forms = decode(json.loads(args.input.read_text()))
        s, cert = exact_sum(q, forms, trace=True)
        result = {'variables': q.n, 'sign_sum': s,
                  'weight': ((1 << q.n) - s) // 2,
                  'bias': str(Fraction(s, 1 << q.n)),
                  'base_value': value(q, forms, 0)}
        if args.certificate:
            result['fibers'] = cert
        print(json.dumps(result, indent=2))
    elif args.spectrum is not None:
        print(json.dumps({'r': args.spectrum, 'degree': 1 << args.spectrum,
                          'ranks': spectrum(args.spectrum)}, indent=2))
    else:
        parser.error('supply --input or --spectrum')


if __name__ == '__main__':
    main()
