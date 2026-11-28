"""Exact compact-quotient and Haar-normalization checks on vector spaces over F_2.

A group element and a linear functional are encoded by binary masks.
Coordinate permutations are implicit; choosing E and B as coordinate subspaces
with E+B=A exercises all choices of relative dimensions.
"""
from fractions import Fraction
from itertools import product
import json


def elements(mask):
    return [x for x in range(mask + 1) if x & ~mask == 0]


def masks(bits):
    return (1 << bits) - 1


def character(chi, point):
    return -1 if (chi & point).bit_count() % 2 else 1


def check_case(e_only, shared, h_dim, g_free, shift, h_scale):
    # A=E_only + L + H + W. B=L+H+W. Γ=L in G=B/H=L+W.
    total = e_only + shared + h_dim + g_free
    e_mask = masks(e_only + shared)
    gamma_mask = masks(shared) << e_only
    h_mask = masks(h_dim) << (e_only + shared)
    w_mask = masks(g_free) << (e_only + shared + h_dim)
    g_mask = gamma_mask | w_mask
    gamma = elements(gamma_mask)
    chars = elements(w_mask)
    ambient_chars = elements(h_mask | w_mask)  # chars of ambient compact K₀=A/E
    compact_kernel = elements(h_mask)
    group = elements(g_mask)
    c = Fraction(len(compact_kernel), 2 ** (total - e_only - shared)) / h_scale
    covol = h_scale * len(chars)
    assert c * covol == 1
    values = {x: ((x ^ shift) * 13 + 3 * x.bit_count() + shift) % 17 for x in group}
    coeffs = {chi: h_scale * sum(character(chi, x) * values[x] for x in group) for chi in chars}
    signed_cancellation = False
    for t0 in chars:
        density = sum(coeffs[chi] * character(chi, t0) for chi in chars)
        assert density == covol * sum(values[t0 ^ t] for t in gamma)
        truncated = sum(values[t0 ^ t] for t in gamma[::2])
        assert covol * truncated <= density <= sum(abs(a) for a in coeffs.values())
        signed_cancellation |= density < sum(abs(a) for a in coeffs.values())
    for chi in ambient_chars:
        avg = Fraction(sum(character(chi, t) for t in compact_kernel), len(compact_kernel))
        assert avg == (0 if chi & h_mask else 1)
        # The raw pushforward from G, averaged on H, retains exactly these coefficients.
        raw = h_scale * sum(character(chi, x) * values[x] for x in group)
        assert raw * avg == coeffs.get(chi, 0)
    return signed_cancellation


def main():
    tests = 0
    cancellations = 0
    for e_only, shared, h_dim, g_free in product(range(3), repeat=4):
        for shift in (0, 3, 5):
            for h_scale in (Fraction(1), Fraction(2, 3), Fraction(7, 5)):
                cancellations += check_case(e_only, shared, h_dim, g_free, shift, h_scale)
                tests += 1
    print(json.dumps({"finite_cases": tests, "cases_with_strict_fourier_triangle_inequality": cancellations,
                      "assertions": ["covolume reciprocal", "exact signed reconstruction for every coset",
                                     "finite subsampling inequality", "compact subgroup character averaging"]}, indent=2))


if __name__ == "__main__":
    main()
