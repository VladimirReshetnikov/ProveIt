#!/usr/bin/env python3
"""Exact arithmetic certificates for the dynamic pseudoinverse exponent.

Standard library only. This checks the algebraic/root and rectangular-exponent
calculations. It does not implement the fast dynamic inverse algorithm, verify
its imported theorem, or prove lower bounds for arbitrary dynamic algorithms.
The global optimization proof for the BNS parameter template is in the paper.
"""
from __future__ import annotations

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction as F
import json
from pathlib import Path


# Polynomials are ascending coefficient lists over Q.
def trim(p):
    p = [F(c) for c in p]
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def add(p, q):
    return trim([(p[i] if i < len(p) else 0) +
                 (q[i] if i < len(q) else 0)
                 for i in range(max(len(p), len(q)))])


def neg(p):
    return [-c for c in p]


def scale(p, c):
    return trim([F(c) * v for v in p])


def mul(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i+j] += x*y
    return trim(r)


def derivative(p):
    return trim([i*p[i] for i in range(1, len(p))] or [0])


def evaluate(p, x):
    r = F(0)
    for c in reversed(p):
        r = r*x + c
    return r


def remainder(p, q):
    p, q = trim(p), trim(q)
    if q == [0]:
        raise ZeroDivisionError("polynomial division by zero")
    while p != [0] and len(p) >= len(q):
        d = len(p)-len(q)
        c = p[-1]/q[-1]
        for j, value in enumerate(q):
            p[d+j] -= c*value
        p = trim(p)
    return p


def sturm(p):
    chain = [trim(p), derivative(p)]
    while chain[-1] != [0]:
        r = neg(remainder(chain[-2], chain[-1]))
        if r == [0]:
            break
        # Positive normalization preserves sign variations and limits growth.
        r = scale(r, 1 / abs(r[-1]))
        chain.append(r)
    return chain


def sign(x):
    return (x > 0) - (x < 0)


def variations(chain, x):
    signs = [sign(evaluate(p, x)) for p in chain]
    signs = [s for s in signs if s]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def isolate(p, lo, hi, precision=42):
    chain = sturm(p)
    left, right = variations(chain, lo), variations(chain, hi)
    assert evaluate(p, lo) != 0 and evaluate(p, hi) != 0
    assert left-right == 1, "interval does not contain exactly one real root"
    initial = (lo, hi, left, right)
    assert evaluate(p, lo)*evaluate(p, hi) < 0
    target = F(1, 10**precision)
    while hi-lo > target:
        mid = (lo+hi)/2
        vm = evaluate(p, mid)
        if vm == 0:
            raise AssertionError("unexpected rational root")
        if sign(vm) == sign(evaluate(p, lo)):
            lo = mid
        else:
            hi = mid
    assert variations(chain, lo)-variations(chain, hi) == 1
    return lo, hi, initial, chain


def decimal(x, precision=38):
    with localcontext() as ctx:
        ctx.prec = precision
        return str(Decimal(x.numerator) / Decimal(x.denominator))


def scalar(x):
    x = F(x)
    return {"exact": str(x), "decimal": decimal(x)}


def interval(lo, hi):
    return {"lower": scalar(lo), "upper": scalar(hi),
            "width": scalar(hi-lo)}


def W(a, b, c):
    x, y, z = sorted((F(a), F(b), F(c)), reverse=True)
    assert z >= 0
    if z == 0:
        return x+y
    excess = max(F(0), (x+y)*z-x*y)
    return x+y+excess*excess/(4*x*y*z)


def template_cost(a, b):
    return {
        "a_plus_b": a+b,
        "inner_reset": W(1, a, b)-a,
        "outer_reset": W(1, 1, b)-b,
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path,
                    default=Path(__file__).resolve().parents[1] /
                    "verification" / "exponent_certificate.json")
    args = ap.parse_args()

    # Algebraic elimination certificate. Let x=t-1, b=1/(4x),
    # a=(4t^2-4t-1)/(4x). If the active branch is used, then
    # 4ab*(G(a,b)-(a+b))=(b^2-6b+1)a^2+2b(1-b)a+b^2.
    # Clearing denominators multiplies this residual by 256*x^4.
    P = trim([17, 152, 328, -2048, 2704, -1408, 256])
    x = trim([-1, 1])
    x2 = mul(x, x)
    A = trim([-1, -4, 4])
    coeff = add(add([1], scale(x, -24)), scale(x2, 16))
    residual = add(add(mul(coeff, mul(A, A)),
                       scale(mul(mul(x, add(scale(x, 4), [-1])), A), 8)),
                   scale(x2, 16))
    assert residual == P

    rlo, rhi, initial, chain = isolate(P, F(13099, 10000), F(131, 100))
    # a(t) increases and b(t) decreases for t>1.
    blo = 1/(4*(rhi-1))
    bhi = 1/(4*(rlo-1))
    alo = rlo-1/(4*(rlo-1))
    ahi = rhi-1/(4*(rhi-1))
    hlo = alo*blo/rhi
    hhi = ahi*bhi/rlo
    assert 0 < alo < ahi < blo < bhi < 1
    assert alo > bhi/(1+bhi)  # active rectangular branch throughout box
    assert rhi < F(4, 3)
    assert 3*hhi < rlo
    assert F(9, 4)*hhi < rlo
    assert F(309905, 10**6) < hlo < hhi < F(309906, 10**6)
    assert F(1309913, 10**6) < rlo < rhi < F(1309914, 10**6)

    # The branch switch of the exact entry-query frontier.
    C = trim([-1, -1, 0, 4])
    b0lo, b0hi, initial0, chain0 = isolate(C, F(76, 100), F(77, 100))
    a0lo, a0hi = b0lo/(1+b0lo), b0hi/(1+b0hi)
    q0lo, q0hi = b0lo+a0lo, b0hi+a0hi

    # End of the curved strip-cache branch: 8 h^2 - 4 h - 1 = 0.
    h1lo, h1hi, initial1, chain1 = isolate([-1,-4,8], F(683,1000), F(684,1000))

    def optimized_strip_profile(hh):
        """Certified intervals for the three branches proved in the paper."""
        if hh <= alo:
            return {"h": scalar(hh), "branch": "plateau", "exponent": interval(rlo,rhi)}
        if hh >= h1hi:
            return {"h": scalar(hh), "branch": "quadratic caches", "exponent": interval(2*hh,2*hh)}
        assert ahi < hh < h1lo
        radicand = (1-hh)**2+1
        sl, sh, _, _ = isolate([-radicand,0,1], F(1), F(2))
        return {"h": scalar(hh), "branch": "curved",
                "exponent": interval((1+hh+sl)/2,(1+hh+sh)/2),
                "b": interval((1-hh+sl)/2,(1-hh+sh)/2),
                "a": scalar(hh)}

    optimized_profiles = [optimized_strip_profile(hh) for hh in
                          [F(0),F(1,2),F(503236,10**6),F(51,100),F(55,100),
                           F(3,5),F(13,20),F(7,10),F(4,5),F(1)]]

    # Fully rational certificate, independent of root numerics. Equality in
    # the strip term is allowed: exponent infima carry the stated +epsilon.
    a = F(503236, 10**6)
    b = F(806678, 10**6)
    h = F(503236, 10**6)
    claimed = F(1309914, 10**6)
    tc = template_cost(a, b)
    qb = {"transformation_strip": W(0, b, a),
          "outer_strip_product": W(0, b, h),
          "compressed_input_strip": b,
          "output_strip": h,
          "local_quadratic_cache_update": 2*h}
    assert h <= a
    assert 2*h < a+b
    assert W(0, b, a) == a+b
    assert W(0, b, h) == b+h
    assert max(tc.values()) == a+b == F(1309914, 10**6)
    assert max(qb.values()) == a+b
    assert all(v <= claimed for v in list(tc.values())+list(qb.values()))
    assert tc["inner_reset"] < claimed
    assert tc["outer_reset"] < claimed

    # Record additional exact profile values; these are formula evaluations,
    # not fitted timings and not globally optimized exponents.
    profile = []
    for hh in [F(0), F(1,10), F(1,5), F(3,10), h, F(31,100),
               F(2,5), F(1,2), F(55,100), F(3,5), F(7,10), F(1)]:
        profile.append({"nullity_exponent": scalar(hh),
                        "square_block_query_exponent": scalar(max(W(hh,b,a), W(hh,b,hh))),
                        "strip_query_exponent": scalar(max(W(0,b,a), W(0,b,hh))),
                        "quadratic_cache_exponent": scalar(2*hh),
                        "fixed_parameter_update_exponent": scalar(max(tc.values()))})

    report = {
        "status": "PASS",
        "arithmetic": "exact Fraction arithmetic; Sturm theorem root isolation",
        "scope": "Algebraic/exponent certificate for the BNS two-parameter template; not a universal dynamic lower bound and not an implementation of its fast backend.",
        "already_known": "The numerical 1.30992 inverse exponent is already stated in arXiv:2610.10494; proposed new contribution is its rank-changing PSD transfer and growing-nullity plateau.",
        "root_polynomial_ascending": [int(c) for c in P],
        "elimination_identity_verified": True,
        "sturm_initial_interval": {
            "lower": str(initial[0]), "upper": str(initial[1]),
            "variations_at_lower": initial[2], "variations_at_upper": initial[3],
            "root_count": initial[2]-initial[3],
            "chain_degrees": [len(p)-1 for p in chain]},
        "rho": interval(rlo, rhi),
        "a_star": interval(alo, ahi),
        "b_star": interval(blo, bhi),
        "square_block_plateau_endpoint": interval(hlo, hhi),
        "strip_cache_nullity_plateau_endpoint": interval(alo, ahi),
        "active_branch_and_order_certified": True,
        "frontier_switch": {
            "polynomial_ascending": [int(c) for c in C],
            "root_count_in_076_077": initial0[2]-initial0[3],
            "b0": interval(b0lo,b0hi), "a0": interval(a0lo,a0hi),
            "q0": interval(q0lo,q0hi)},
        "rational_certificate": {
            "a": scalar(a), "b": scalar(b), "nullity_exponent": scalar(h),
            "certified_base_exponent": scalar(claimed),
            "actual_maximum_displayed_exponent": scalar(a+b),
            "epsilon_convention": "For every fixed epsilon > 0, the arithmetic-operation bound is O_epsilon(n^(certified_base_exponent + epsilon)).",
            "rebuild_slacks": {k: scalar(claimed-v) for k,v in tc.items()},
            "strip_query_slack": scalar(a-h),
            "fixed_parameter_strip_plateau_endpoint": scalar(a),
            "fixed_parameter_square_block_plateau_endpoint": scalar(a*b/(a+b)),
            "update_terms": {k: scalar(v) for k,v in tc.items()},
            "query_and_local_terms": {k: scalar(v) for k,v in qb.items()}},
        "fixed_parameter_profiles": profile,
        "optimized_strip_cache_curve": {
            "definition": "min_{0<=a<=b<=1} max(a+b,W(1,a,b)-a,W(1,1,b)-b,b+h,2h)",
            "plateau": "rho for 0<=h<=a_star",
            "curved": "(1+h+sqrt((1-h)^2+1))/2 for a_star<=h<=(1+sqrt(3))/4",
            "quadratic": "2h for (1+sqrt(3))/4<=h<=1",
            "curved_branch_endpoint": interval(h1lo,h1hi),
            "endpoint_polynomial_ascending": [-1,-4,8],
            "endpoint_sturm_root_count": initial1[2]-initial1[3],
            "profiles": optimized_profiles,
            "optimality_scope": "Only the displayed cache implementation and BNS parameter template, not all algorithms."
        },
        "proof_boundary": "Global minimality and uniqueness rely on the analytic monotone-frontier proof in the accompanying manuscript; this script certifies its exact polynomial and interval computations.",
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")
    print("PASS: exact elimination identity, Sturm isolation, branch conditions, and rational exponents")
    print("rho in ["+decimal(rlo,20)+", "+decimal(rhi,20)+"]")
    print("strip-cache nullity plateau endpoint in ["+decimal(alo,20)+", "+decimal(ahi,20)+"]")
    print("a=h=.503236, b=.806678: max base exponent = 1.309914 (plus any fixed epsilon)")
    print(str(args.output))


if __name__ == "__main__":
    main()
