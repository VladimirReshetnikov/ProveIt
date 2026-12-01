#!/usr/bin/env python3
"""Exact finite tests of the new argument's character algebra.

No external packages. No numerical L-function computations. These tests are
not a proof of Goldfeld or BSD, and do not construct the full arithmetic tower.
Represent a product of d_i by the bitmask of its generator indices. All d_i
are negative, so the real sign is (-1)**popcount(mask).
"""
from itertools import product
from functools import lru_cache
from math import comb
from random import Random


def xor_span_extend(space, v):
    return space | frozenset(x ^ v for x in space)


@lru_cache(None)
def subspaces(n):
    """Enumerate every F_2-subspace of F_2^n by adjoining one vector."""
    zero = frozenset([0])
    seen = {zero}
    todo = [zero]
    while todo:
        u = todo.pop()
        for v in range(1, 1 << n):
            if v not in u:
                t = xor_span_extend(u, v)
                if t not in seen:
                    seen.add(t)
                    todo.append(t)
    return tuple(sorted(seen, key=lambda x: (len(x), tuple(sorted(x)))))


def gaussian_binomial(n, k):
    a = b = 1
    for i in range(k):
        a *= (1 << n) - (1 << i)
        b *= (1 << k) - (1 << i)
    assert a % b == 0
    return a // b


def build_profile(n, j, base_signs, old_alg, old_an):
    """Independent recurrence using largest generator, not closed formula."""
    old_n = 1 << (j - 1)
    assert len(base_signs) == len(old_alg) == len(old_an) == old_n
    signs = list(base_signs)
    alg = list(old_alg)
    an = list(old_an)
    for i in range(j, n + 1):
        new_signs = [-s for s in signs]
        new_ranks = [int(s == -1) for s in new_signs]
        signs.extend(new_signs)
        alg.extend(new_ranks)
        an.extend(new_ranks)
    return signs, alg, an


def test_all_subspaces(max_n=5):
    rng = Random(20261201)
    cases = pairs = real_cases = 0
    for n in range(1, max_n + 1):
        spaces = subspaces(n)
        expected = sum(gaussian_binomial(n, k) for k in range(n + 1))
        assert len(spaces) == expected
        for j in range(1, n + 1):
            h0 = 1 << (j - 1)
            dj = h0
            prefix = frozenset(range(1 << j))
            # Exhaust every old sign pattern for <= 4 old characters;
            # for larger old spaces use constant, singleton and random profiles.
            if h0 <= 4:
                patterns = list(product((-1, 1), repeat=h0))
            else:
                patterns = [(-1,) * h0, (1,) * h0]
                patterns += [tuple(-1 if a == b else 1 for a in range(h0))
                             for b in range(h0)]
                patterns += [tuple(rng.choice((-1, 1)) for _ in range(h0))
                             for _ in range(10)]
            upper_cone = [u for u in spaces if prefix <= u]
            for base_signs in patterns:
                # Allow unrestricted old algebraic ranks, and impose only
                # functional-equation parity on old analytic ranks.
                old_alg = [rng.randrange(7) for _ in range(h0)]
                old_an = [int(s == -1) + 2*rng.randrange(4) for s in base_signs]
                signs, alg, an = build_profile(n, j, base_signs, old_alg, old_an)
                ca = sum(r - int(s == -1) for r, s in zip(old_alg, base_signs))
                cn = sum(r - int(s == -1) for r, s in zip(old_an, base_signs))
                assert cn >= 0 and cn % 2 == 0
                for b in range(1 << n):
                    expected_sign = base_signs[b % h0] * (-1)**((b // h0).bit_count())
                    assert signs[b] == expected_sign
                    assert signs[b ^ dj] == -signs[b]
                    pairs += 1
                for u in upper_cone:
                    assert sum(signs[b] == -1 for b in u) * 2 == len(u)
                    assert sum(alg[b] for b in u) == len(u)//2 + ca
                    assert sum(an[b] for b in u) == len(u)//2 + cn
                    assert sum(an[b] - alg[b] for b in u) == cn - ca
                    cases += 1
        # Initial-family corollary: all components, every subfield.
        for rank0 in (0, 1):
            signs, alg, an = build_profile(n, 1, [(-1)**rank0], [rank0], [rank0])
            for u in spaces:
                totally_real = all(b.bit_count() % 2 == 0 for b in u)
                expected_rank = len(u)*rank0 if totally_real else len(u)//2
                assert sum(alg[b] for b in u) == sum(an[b] for b in u) == expected_rank
                real_cases += 1
        print(f"dimension {n}: all {len(spaces)} subspaces enumerated")
    print(f"root-sign character evaluations: {pairs:,}")
    print(f"upper-cone rank/defect tests: {cases:,}")
    print(f"real/imaginary rank tests: {real_cases:,}")


def test_height_arithmetic():
    # In the proof log_2 p <= n(n-1) + 2n^2(n-1) h_2(alpha).
    # Check the integer coefficient relaxations for D=2^i and the stated cutoff.
    checks = 0
    for i in range(1, 11):
        D = 1 << i
        exponent = D*D + 2*i*D**3
        for n in range(2, D + 1):
            assert n*(n-1) <= D*D
            assert 2*n*n*(n-1) <= 2*D**3
            assert n*(n-1) + 2*n*n*(n-1)*i <= exponent
            checks += 1
    # Concrete discriminant/Mahler bound for integral quadratic polynomials
    # with real roots (all computations here are exact integer inequalities).
    # For roots a,b integral and leading coefficient 1, M=(max(1,|a|)*max(1,|b|)).
    for a in range(-25, 26):
        for b in range(a+1, 26):
            M = max(1, abs(a))*max(1, abs(b))
            assert (a-b)**2 <= 4*M**2
            checks += 1
    print(f"discriminant-height arithmetic checks: {checks:,}")


if __name__ == '__main__':
    test_all_subspaces()
    test_height_arithmetic()
    print('PASS: all finite exact-arithmetic checks. No analytic claims tested.')
