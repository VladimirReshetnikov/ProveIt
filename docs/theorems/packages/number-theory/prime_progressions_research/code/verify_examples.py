#!/usr/bin/env python3
"""Exact finite certificates for simultaneous maximal orders of small ratios.

Standard library only; Python >= 3.8.  Run from any directory:

    python3 verify_examples.py
    python3 verify_examples.py --search

The default output directory is ../data relative to this file.  All calculations
use integers.  Primality is certified by exhaustive trial division.  This program
checks finite arithmetic examples; it does not verify the asymptotic theorem or
any analytic hypothesis used in its proof.

For p - 1 = 2*R*Q, where R is a power of the odd prime r and Q is another
odd prime, checking injectivity of
    a -> a**((p-1)//r) and a -> a**((p-1)//Q) modulo p, 1 <= a <= H,
ensures that every nontrivial ratio a/b has order divisible by R*Q.  Euler's
criterion then distinguishes its two possible orders, R*Q and 2*R*Q.  The
fifth example has R=r**2, so squarefreeness is not assumed.  The mathematical
criterion applies to arbitrary R by testing every odd prime divisor of p-1.

In addition to this compact certificate, every reduced ratio is checked directly
using the complete factorization of p-1.  For the first three examples, every
exponent modulo p-1 is checked exhaustively.  The largest example instead uses
the full collection of exact order certificates; --full-check-all also runs its
roughly 802 million elementary modular multiplications, if desired.
"""

import argparse
import json
from math import gcd, isqrt
from pathlib import Path


EXAMPLES = (
    {"H": 5, "p": 3539, "r": 29, "Q": 61},
    {"H": 10, "p": 36563, "r": 101, "Q": 181},
    {"H": 20, "p": 433883, "r": 401, "Q": 541},
    {"H": 50, "p": 16034219, "r": 2503, "Q": 3203},
    {"H": 10, "p": 5488139, "r": 101, "Q": 269, "r_exponent": 2},
)

PROGRESSION = {"first_prime": 27779, "common_difference": 24, "length": 4}


def require(condition, message):
    """Do not use assert: verification must remain active under python -O."""
    if not condition:
        raise ArithmeticError(message)


def is_prime(n):
    """Deterministic trial division, sufficient for the supplied small examples."""
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def next_prime(n):
    candidate = max(2, n + 1)
    while not is_prime(candidate):
        candidate += 1
    return candidate


def subgroup_images(H, p, r, Q):
    n = p - 1
    return {
        "r": [pow(a, n // r, p) for a in range(1, H + 1)],
        "Q": [pow(a, n // Q, p) for a in range(1, H + 1)],
    }


def find_example(H, r_exponent=1):
    """Reproduce the supplied examples: fix r just above H^2, increase Q."""
    r = next_prime(H * H)
    R = r ** r_exponent
    Q = r
    for _ in range(1000000):
        Q = next_prime(Q)
        p = 2 * R * Q + 1
        if p % 8 != 3 or not is_prime(p):
            continue
        images = subgroup_images(H, p, r, Q)
        if len(set(images["r"])) == H and len(set(images["Q"])) == H:
            result = {"H": H, "p": p, "r": r, "Q": Q}
            if r_exponent != 1:
                result["r_exponent"] = r_exponent
            return result
    raise ArithmeticError("Search limit reached for H=%d" % H)


def multiplicative_order(x, p, prime_divisors):
    """Exact order by removing factors from p-1; factors are certified outside."""
    order = p - 1
    for q in prime_divisors:
        while order % q == 0 and pow(x, order // q, p) == 1:
            order //= q
    require(pow(x, order, p) == 1, "Order does not annihilate the element")
    witnesses = {
        str(q): pow(x, order // q, p)
        for q in prime_divisors
        if order % q == 0
    }
    require(all(y != 1 for y in witnesses.values()), "Order is not minimal")
    return order, witnesses


def exhaustive_exponent_check(H, p, m):
    """Check the power map on [1,H] for every 0 <= k < p-1."""
    bases = list(range(1, H + 1))
    values = [1] * H
    legendre_values = [pow(a, m, p) for a in bases]
    injective_count = 0
    for k in range(p - 1):
        if k == 0:
            require(values == [1] * H, "Exponent zero has an incorrect value")
        elif k == m:
            require(values == legendre_values, "Middle exponent is not Euler's map")
            require(len(set(values)) == 2, "Expected both quadratic-sign classes")
            for i in range(H):
                for j in range(H):
                    require(
                        (values[i] == values[j])
                        == (legendre_values[i] == legendre_values[j]),
                        "Middle exponent merges incorrect sign classes",
                    )
        else:
            require(len(set(values)) == H, "Collision at exponent %d" % k)
            injective_count += 1
        values = [(value * a) % p for value, a in zip(values, bases)]
    require(values == [1] * H, "Fermat cycle failed to close")
    require(injective_count == p - 3, "Wrong number of injective exponents")
    return {
        "performed": True,
        "exponents_checked": p - 1,
        "injective_exponents": injective_count,
        "exceptional_exponents": [0, m],
        "base_exponent_residues_checked": H * (p - 1),
        "fermat_cycle_closes": True,
    }


def verify_example(spec, full_work_limit, full_check_all=False):
    H, p, r, Q = (spec[key] for key in ("H", "p", "r", "Q"))
    r_exponent = spec.get("r_exponent", 1)
    R = r ** r_exponent
    require(H >= 2, "Need H >= 2")
    require(r_exponent >= 1, "Prime-power exponent must be positive")
    require(p == 2 * R * Q + 1, "Factorization p-1=2RQ failed")
    require(p % 8 == 3, "p is not 3 modulo 8")
    require(2 < r < Q, "r,Q are not distinct odd factors")
    require(r > H * H, "These examples promise r > H^2")
    require(all(is_prime(t) for t in (p, r, Q)), "Trial-division primality failed")
    require(p > H * H, "Ratio residues need the stated injectivity range")
    n, m = p - 1, R * Q
    factors = (2, r, Q)

    images = subgroup_images(H, p, r, Q)
    require(len(set(images["r"])) == H, "Collision in the r test")
    require(len(set(images["Q"])) == H, "Collision in the Q test")
    image_certificates = {
        "exclude_missing_r_factor": {
            "exponent": n // r,
            "residues_for_bases_1_through_H": images["r"],
            "distinct_count": len(set(images["r"])),
        },
        "exclude_missing_Q_factor": {
            "exponent": n // Q,
            "residues_for_bases_1_through_H": images["Q"],
            "distinct_count": len(set(images["Q"])),
        },
    }

    ratio_certificates = []
    ratio_residues = set()
    order_counts = {str(m): 0, str(n): 0}
    for a in range(1, H + 1):
        for b in range(1, H + 1):
            if a == b or gcd(a, b) != 1:
                continue
            x = a * pow(b, -1, p) % p
            require(x not in (0, 1), "Invalid nontrivial reduced ratio")
            require(x not in ratio_residues, "Distinct reduced ratios collided")
            ratio_residues.add(x)
            euler_value = pow(x, m, p)
            require(euler_value in (1, p - 1), "Euler criterion failed")
            sign = 1 if euler_value == 1 else -1
            expected = m if sign == 1 else n
            order, minimality_witnesses = multiplicative_order(x, p, factors)
            require(order == expected, "Ratio order is not the expected maximum")
            r_test, Q_test = pow(x, n // r, p), pow(x, n // Q, p)
            require(r_test != 1 and Q_test != 1, "Ratio lies in a forbidden subgroup")
            # For p == 3 (mod 4), negation exchanges the two maximal orders.
            negative_order, _ = multiplicative_order((-x) % p, p, factors)
            require(negative_order == (n if sign == 1 else m), "Negation law failed")
            order_counts[str(order)] += 1
            ratio_certificates.append({
                "a": a,
                "b": b,
                "residue_a_over_b": x,
                "legendre_symbol": sign,
                "exact_order": order,
                "expected_order": expected,
                "r_test_residue": r_test,
                "Q_test_residue": Q_test,
                "order_minimality_witnesses": minimality_witnesses,
                "negative_ratio_exact_order": negative_order,
            })

    sign_classes = {"quadratic_residues": [], "quadratic_nonresidues": []}
    for a in range(1, H + 1):
        sign_classes["quadratic_residues" if pow(a, m, p) == 1
                     else "quadratic_nonresidues"].append(a)
    require(1 in sign_classes["quadratic_residues"], "One must be a square")
    require(2 in sign_classes["quadratic_nonresidues"], "Two must be a nonresidue")

    if full_check_all or H * n <= full_work_limit:
        full_check = exhaustive_exponent_check(H, p, m)
    else:
        full_check = {
            "performed": False,
            "reason": "Exceeds configured exhaustive work limit; all ratio orders certified directly",
            "base_exponent_residues_if_performed": H * n,
            "expected_injective_exponents": n - 2,
            "exceptional_exponents": [0, m],
        }

    return {
        **spec,
        "R": R,
        "r_exponent": r_exponent,
        "m": m,
        "p_minus_one": n,
        "prime_factorization_p_minus_one": {"2": 1, str(r): r_exponent, str(Q): 1},
        "primality": {
            "method": "Trial division by 2 and every odd integer through floor(sqrt(number))",
            "certified_numbers": [p, r, Q],
            "trial_division_limits": {str(t): isqrt(t) for t in (p, r, Q)},
        },
        "subgroup_injectivity_certificates": image_certificates,
        "ordered_unequal_base_pairs_covered": H * (H - 1),
        "distinct_reduced_positive_ratios_checked": len(ratio_certificates),
        "distinct_ratio_residues_checked": len(ratio_residues),
        "ratio_order_counts": order_counts,
        "middle_exponent_sign_classes": sign_classes,
        "full_exponent_check": full_check,
        "ratio_certificates": ratio_certificates,
        "status": "PASS",
    }


def prime_factorization(n):
    factors = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def find_progression():
    """Small deterministic search, used only by --search."""
    for first in range(1019, 1000000, 24):
        primes = [first + 24 * j for j in range(4)]
        if not all(is_prime(p) for p in primes):
            continue
        factors = {p: tuple(prime_factorization(p - 1)) for p in primes}
        if not all(multiplicative_order(24, p, factors[p])[0] == p - 1 for p in primes):
            continue
        if not all(multiplicative_order(a, p, factors[p])[0] in ((p - 1) // 2, p - 1)
                   for p in primes for a in primes if a != p):
            continue
        return {"first_prime": first, "common_difference": 24, "length": 4}
    raise ArithmeticError("Progression search exhausted its range")


def verify_progression(spec):
    first, difference, length = (spec[key] for key in
                                 ("first_prime", "common_difference", "length"))
    primes = [first + difference * j for j in range(length)]
    require(length >= 3 and difference > 0, "Invalid arithmetic progression")
    require(all(p % 8 == 3 and is_prime(p) for p in primes), "Progression prime test failed")
    vertex_certificates, pair_certificates = [], []
    for p in primes:
        factorization = prime_factorization(p - 1)
        factors = tuple(factorization)
        product = 1
        for q, exponent in factorization.items():
            require(is_prime(q), "Factor is not prime")
            product *= q ** exponent
        require(product == p - 1, "Factorization does not reconstruct p-1")
        step_order, witnesses = multiplicative_order(difference % p, p, factors)
        require(step_order == p - 1, "Common difference is not a primitive root")
        vertex_certificates.append({
            "prime": p,
            "factorization_p_minus_one": {str(q): e for q, e in factorization.items()},
            "common_difference_order": step_order,
            "order_minimality_witnesses": witnesses,
        })
        for a in primes:
            if a == p:
                continue
            x = a % p
            euler_value = pow(x, (p - 1) // 2, p)
            require(euler_value in (1, p - 1), "Euler criterion failed in progression")
            sign = 1 if euler_value == 1 else -1
            expected = (p - 1) // 2 if sign == 1 else p - 1
            order, witnesses = multiplicative_order(x, p, factors)
            require(order == expected, "A mutual prime residue has insufficient order")
            pair_certificates.append({
                "base_prime": a,
                "modulus_prime": p,
                "residue": x,
                "legendre_symbol": sign,
                "exact_order": order,
                "expected_order": expected,
                "order_minimality_witnesses": witnesses,
            })
    return {
        **spec,
        "primes": primes,
        "vertex_certificates": vertex_certificates,
        "ordered_pair_certificates": pair_certificates,
        "scope": "Primitive common difference and mutual maximal orders; no bounded-ratio interval claim",
        "status": "PASS",
    }


def render_summary(result):
    lines = [
        "EXACT FINITE VERIFICATION: SIMULTANEOUS ORDERS OF SMALL RATIOS",
        "",
        "All results below use exact integer arithmetic and standard-library Python.",
        "Primality is checked by exhaustive trial division, not a probable-prime test.",
        "The asymptotic theorem and its analytic assumptions are not tested by this script.",
        "",
        "For each example, p-1=2RQ and p=3 (mod 8), where R=r or R=r^2.",
        "Every reduced ratio a/b with 1<=a,b<=H and a!=b has order m=RQ when its",
        "Legendre symbol is +1, and order 2m=p-1 when its Legendre symbol is -1.",
        "The negated ratios were checked too.",
        "",
    ]
    for case in result["examples"]:
        lines.extend([
            "H={H}: p={p}, R={R}={r}^{r_exponent}, Q={Q}, m={m}.  PASS".format(**case),
            "  Reduced positive ratios checked: %d" % case["distinct_reduced_positive_ratios_checked"],
            "  Counts by exact order: %s" % json.dumps(case["ratio_order_counts"], sort_keys=True),
            "  Both subgroup-test power maps on [1,H] are injective.",
            "  Quadratic residues in [1,H]: %s" % case["middle_exponent_sign_classes"]["quadratic_residues"],
            "  Quadratic nonresidues in [1,H]: %s" % case["middle_exponent_sign_classes"]["quadratic_nonresidues"],
        ])
        full = case["full_exponent_check"]
        if full["performed"]:
            lines.append("  Exhaustive exponent check: all %d residues k modulo p-1; %d injective power maps."
                         % (full["exponents_checked"], full["injective_exponents"]))
        else:
            lines.append("  All exponents certified via exact ratio orders; exhaustive exponent loop not run.")
        lines.extend([
            "  Exceptional exponent classes: 0 (all outputs 1) and m (exactly the quadratic-sign classes).",
            "",
        ])
    progression = result["progression"]
    lines.extend([
        "FOUR-PRIME ARITHMETIC PROGRESSION",
        "  Primes: %s" % progression["primes"],
        "  Common difference: %d; primitive at every prime." % progression["common_difference"],
        "  Every ordered pair of distinct primes has the maximal order allowed by its quadratic sign.",
    ])
    for pair in progression["ordered_pair_certificates"]:
        lines.append("  ord_{modulus_prime}({base_prime})={exact_order}; Legendre symbol {legendre_symbol:+d}."
                     .format(**pair))
    lines.extend([
        "  This progression has a separate finite certificate; no bounded-ratio interval assertion is made for it.",
        "",
    ])
    lines.extend([
        "Interpretation of the compact certificate:",
        "If ord(a/b) is missing any copy of r or Q from m, it divides (p-1)/r or (p-1)/Q.",
        "The corresponding power map would collide at a,b.  Both maps are injective,",
        "so the order is m or 2m; Euler's criterion chooses which.",
        "Every other exponent class modulo 2m is injective on [1,H], since a collision would",
        "force m to divide that exponent.  The JSON also gives direct order-minimality witnesses.",
        "",
        "Reproduce: python3 code/verify_examples.py",
        "Regenerate the examples as well: python3 code/verify_examples.py --search",
        "Optional expensive check: python3 code/verify_examples.py --full-check-all",
        "",
    ])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--output-dir", type=Path,
                        default=Path(__file__).resolve().parent.parent / "data")
    parser.add_argument("--search", action="store_true",
                        help="Regenerate and verify the five ratio examples and progression deterministically")
    parser.add_argument("--max-full-work", type=int, default=10000000,
                        help="Maximum H*(p-1) for an exhaustive exponent loop (default: 10000000)")
    parser.add_argument("--full-check-all", action="store_true",
                        help="Exhaustively check exponents even for the largest example (expensive)")
    args = parser.parse_args()
    require(args.max_full_work >= 0, "Work limit must be nonnegative")
    specs = list(EXAMPLES)
    if args.search:
        regenerated = [find_example(spec["H"], spec.get("r_exponent", 1)) for spec in EXAMPLES]
        require(regenerated == specs, "Regenerated examples differ from the recorded examples")
        require(find_progression() == PROGRESSION, "Regenerated progression differs")
    verified = [verify_example(spec, args.max_full_work, args.full_check_all) for spec in specs]
    result = {
        "schema_version": 1,
        "scope": "Exact finite arithmetic certificates, not an asymptotic or formal proof",
        "arithmetic": "Exact Python integers; no third-party packages; deterministic trial-division primality",
        "examples": verified,
        "progression": verify_progression(PROGRESSION),
        "status": "PASS",
    }
    args.output_dir.mkdir(parents=True, exist_ok=True)
    json_path = args.output_dir / "verification_results.json"
    text_path = args.output_dir / "verification_summary.txt"
    json_path.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    summary = render_summary(result)
    text_path.write_text(summary, encoding="utf-8")
    print(summary, end="")
    print("Wrote %s" % json_path)
    print("Wrote %s" % text_path)


if __name__ == "__main__":
    main()
