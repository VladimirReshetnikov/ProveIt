#!/usr/bin/env python3
"""Reproducible finite and numerical checks for quantum decorrelation.

This program is supporting evidence, not a proof of the universal channel
minimax theorem.  Exact arithmetic is used for finite partition identities;
floating point and arbitrary precision are used for density-matrix and
entropy illustrations.  Run from any directory with Python 3, numpy, mpmath.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import json
import math
from pathlib import Path
import platform

import mpmath as mp
import numpy as np

Partition = tuple[tuple[int, ...], ...]
Law = dict[Partition, Fraction]
SEED = 20261128
TOL = 2e-10


def canonical(blocks) -> Partition:
    return tuple(sorted((tuple(sorted(b)) for b in blocks if b), key=lambda b: b[0]))


@lru_cache(maxsize=None)
def partitions(n: int) -> tuple[Partition, ...]:
    """Enumerate set partitions once, without labels on the blocks."""
    if n == 0:
        return ((),)
    ans = []
    for pi in partitions(n - 1):
        ans.append(pi + ((n - 1,),))
        for j in range(len(pi)):
            ans.append(pi[:j] + (pi[j] + (n - 1,),) + pi[j + 1:])
    return tuple(ans)


def falling(m: int, k: int) -> int:
    return math.prod(range(m - k + 1, m + 1)) if k <= m else 0


@lru_cache(maxsize=None)
def uniform_label_law(n: int, m: int) -> Law:
    """The exact partition law of n independent uniform labels in [m]."""
    if m < 1:
        raise ValueError("At least one label/copy is required.")
    return {pi: Fraction(falling(m, len(pi)), m**n)
            for pi in partitions(n) if len(pi) <= m}


@lru_cache(maxsize=None)
def label_law(n: int, probs: tuple[Fraction, ...]) -> Law:
    """Direct enumeration, independent of the uniform falling-factorial law."""
    assert probs and all(p >= 0 for p in probs) and sum(probs) == 1
    ans = defaultdict(Fraction)
    for labels in product(range(len(probs)), repeat=n):
        w = math.prod(probs[a] for a in labels)
        if w:
            pi = canonical(tuple(i for i, a in enumerate(labels) if a == j)
                           for j in range(len(probs)))
            ans[pi] += w
    return dict(ans)


@lru_cache(maxsize=None)
def fixed_block_law(n: int, m: int) -> Law:
    """Random site relabeling of one balanced partition into min(m,n) blocks."""
    if n < 1 or m < 1:
        raise ValueError("Positive site and copy counts are required.")
    m = min(m, n)
    q, r = divmod(n, m)
    shape = tuple(sorted([q + 1] * r + [q] * (m - r)))
    chosen = [pi for pi in partitions(n)
              if tuple(sorted(map(len, pi))) == shape]
    return {pi: Fraction(1, len(chosen)) for pi in chosen}


def block_hits(pi: Partition, mask: int) -> int:
    return sum(any(mask & (1 << i) for i in block) for block in pi)


def support_coefficient(law: Law, mask: int) -> Fraction:
    r = mask.bit_count()
    assert r >= 2
    expected = sum((w * block_hits(pi, mask) for pi, w in law.items()), Fraction())
    return (r - expected) / (r - 1)


def exchangeable_coefficient(n: int, law: Law) -> Fraction:
    expected = sum((w * len(pi) for pi, w in law.items()), Fraction())
    return (n - expected) / (n - 1)


def fragment_law(n: int, outer: Law, inner_probs: tuple[Fraction, ...]) -> Law:
    """Independently fragment each outer block according to inner label law."""
    out = defaultdict(Fraction)
    for pi, w in outer.items():
        choices = []
        for block in pi:
            local = label_law(len(block), inner_probs)
            choices.append([(tuple(tuple(block[i] for i in c) for c in sigma), v)
                            for sigma, v in local.items()])
        for selected in product(*choices):
            blocks = [b for sigma, _ in selected for b in sigma]
            out[canonical(blocks)] += w * math.prod(v for _, v in selected)
    return dict(out)


def partial_trace(rho: np.ndarray, dims: tuple[int, ...], keep) -> np.ndarray:
    keep = tuple(sorted(keep))
    tensor = np.asarray(rho).reshape(dims + dims)
    current = list(range(len(dims)))
    for site in reversed(range(len(dims))):
        if site not in keep:
            axis = current.index(site)
            tensor = np.trace(tensor, axis1=axis, axis2=axis + len(current))
            current.pop(axis)
    d = math.prod(dims[i] for i in keep)
    return tensor.reshape(d, d)


def partition_product(rho: np.ndarray, dims: tuple[int, ...], pi: Partition) -> np.ndarray:
    tensor = np.ones((1, 1), dtype=complex)
    order = []
    for block in pi:
        tensor = np.kron(tensor, partial_trace(rho, dims, block))
        order.extend(block)
    n = len(dims)
    arranged_dims = tuple(dims[i] for i in order)
    axes = [order.index(i) for i in range(n)]
    return tensor.reshape(arranged_dims + arranged_dims).transpose(
        axes + [n + a for a in axes]).reshape(rho.shape)


def recombine(rho: np.ndarray, dims: tuple[int, ...], law: Law) -> np.ndarray:
    out = np.zeros_like(rho, dtype=complex)
    for pi, w in law.items():
        out += float(w) * partition_product(rho, dims, pi)
    return out


def entropy(rho: np.ndarray) -> float:
    vals = np.linalg.eigvalsh((rho + rho.conj().T) / 2)
    if vals.min() < -TOL:
        raise AssertionError(f"Negative eigenvalue: {vals.min()}")
    vals = vals[vals > 1e-15]
    return float(-np.sum(vals * np.log(vals)))


def total_correlation(rho: np.ndarray, dims: tuple[int, ...]) -> float:
    return sum(entropy(partial_trace(rho, dims, (i,)))
               for i in range(len(dims))) - entropy(rho)


def random_state(rng: np.random.Generator, d: int, rank: int) -> np.ndarray:
    a = rng.normal(size=(d, rank)) + 1j * rng.normal(size=(d, rank))
    rho = a @ a.conj().T
    return rho / np.trace(rho)


def mp_fraction(f: Fraction):
    return mp.mpf(f.numerator) / f.denominator


def rare_coefficients(n: int, law: Law):
    """Nonnegative exact Bernstein coefficients for rare common-bit outputs.

    coeff[mask][(K,j)] multiplies epsilon**j * (1-epsilon)**(K-j).
    Keeping Bernstein terms avoids cancellation at extremely small epsilon.
    """
    coeff = [defaultdict(Fraction) for _ in range(1 << n)]
    for pi, w in law.items():
        block_masks = [sum(1 << i for i in block) for block in pi]
        k = len(pi)
        for selected in range(1 << k):
            mask = 0
            for j, block_mask in enumerate(block_masks):
                if selected & (1 << j):
                    mask |= block_mask
            coeff[mask][k, selected.bit_count()] += w
    return coeff


def rare_output_probabilities(n: int, law: Law, epsilon, coeff=None):
    if coeff is None:
        coeff = rare_coefficients(n, law)
    e = mp.mpf(epsilon)
    return [sum((mp_fraction(c) * e**j * (1-e)**(k-j)
                 for (k, j), c in terms.items()), mp.mpf(0))
            for terms in coeff]


def binary_entropy(e):
    return -e * mp.log(e) - (1-e) * mp.log1p(-e)


def rare_ratio(n: int, law: Law, epsilon, coeff=None):
    e = mp.mpf(epsilon)
    p = rare_output_probabilities(n, law, e, coeff)
    h = -sum((x * mp.log(x) for x in p if x), mp.mpf(0))
    return (n * binary_entropy(e) - h) / ((n-1) * binary_entropy(e))


def exact_checks():
    support_count = 0
    fixed_rows = []
    occupancy_rows = []
    assignment_rows = []
    for n in range(2, 8):
        for m in range(1, n + 2):
            law = fixed_block_law(n, m)
            assert sum(law.values()) == 1
            target = Fraction(max(n-m, 0), n-1)
            observed = Fraction(-1)
            for mask in range(1 << n):
                if mask.bit_count() >= 2:
                    c = support_coefficient(law, mask)
                    assert c <= target
                    observed = max(observed, c)
                    support_count += 1
            assert observed == target
            assert exchangeable_coefficient(n, law) == target
            fixed_rows.append({"n": n, "m": m, "partitions": len(law),
                               "coefficient": str(target)})
        for m in (1, 2, 3, 4, 8):
            law = uniform_label_law(n, m)
            assert sum(law.values()) == 1
            expected = sum((w * len(pi) for pi, w in law.items()), Fraction())
            formula = m * (1 - Fraction(m-1, m)**n)
            assert expected == formula
            c = exchangeable_coefficient(n, law)
            assert max(support_coefficient(law, mask)
                       for mask in range(1 << n) if mask.bit_count() >= 2) == c
            occupancy_rows.append({"n": n, "m": m,
                                   "expected_occupied": str(expected),
                                   "coefficient": str(c)})
    for n in range(2, 7):
        for m in (1, 2, 3, 4):
            probs = (Fraction(1, m),) * m
            assert label_law(n, probs) == uniform_label_law(n, m)
            assignment_rows.append({"n": n, "m": m, "assignments": m**n})
    p = (Fraction(1, 3), Fraction(2, 3))
    q = (Fraction(1, 4), Fraction(3, 4))
    pq = tuple(a*b for a in p for b in q)
    semigroup_rows = []
    for n in range(2, 6):
        direct = label_law(n, pq)
        assert fragment_law(n, label_law(n, p), q) == direct
        assert fragment_law(n, label_law(n, q), p) == direct
        semigroup_rows.append({"n": n, "partitions": len(direct)})
    return {"status": "passed", "arithmetic": "Python fractions.Fraction",
            "fixed_block_support_checks": support_count,
            "fixed_block_laws": fixed_rows, "occupancy_identities": occupancy_rows,
            "assignment_enumerations": assignment_rows,
            "independent_fragmentation_semigroup": semigroup_rows}


def quantum_checks():
    rng = np.random.default_rng(SEED)
    p = (Fraction(1, 3), Fraction(2, 3))
    q = (Fraction(1, 4), Fraction(3, 4))
    pq = tuple(a*b for a in p for b in q)
    count = 0
    max_trace_error = 0.0
    max_marginal_error = 0.0
    max_semigroup_error = 0.0
    max_entropy_bound_excess = 0.0
    max_noncommutativity = 0.0
    rows = []
    for dims in ((2, 2), (2, 2, 2), (2, 3, 2), (2, 2, 2, 2)):
        n, d = len(dims), math.prod(dims)
        for trial, rank in enumerate((1, 2, 3, d, d, d)):
            rho = random_state(rng, d, rank)
            tc = total_correlation(rho, dims)
            assert tc > 1e-5
            laws = [(f"fixed_{m}", fixed_block_law(n, m)) for m in range(1, n+1)]
            laws += [(f"uniform_{m}", uniform_label_law(n, m)) for m in (2, 3, 4)]
            laws += [("nonuniform", label_law(n, (Fraction(1, 5), Fraction(3, 10), Fraction(1, 2))))]
            for name, law in laws:
                out = recombine(rho, dims, law)
                trace_error = float(abs(np.trace(out)-1))
                hermitian_error = float(np.linalg.norm(out-out.conj().T))
                min_eigenvalue = float(np.linalg.eigvalsh(out).min())
                marginal_error = max(float(np.linalg.norm(partial_trace(out, dims, (i,))
                                    - partial_trace(rho, dims, (i,)))) for i in range(n))
                coefficient = float(exchangeable_coefficient(n, law))
                ratio = total_correlation(out, dims) / tc
                bound_excess = ratio - coefficient
                assert trace_error < TOL and hermitian_error < TOL
                assert min_eigenvalue > -TOL and marginal_error < TOL
                assert bound_excess < TOL and ratio > -TOL
                max_trace_error = max(max_trace_error, trace_error)
                max_marginal_error = max(max_marginal_error, marginal_error)
                max_entropy_bound_excess = max(max_entropy_bound_excess, bound_excess)
                rows.append({"dims": list(dims), "trial": trial, "rank": rank,
                             "law": name, "input_TC": tc, "output_ratio": ratio,
                             "sharp_upper_bound": coefficient})
                count += 1
            first = recombine(recombine(rho, dims, label_law(n, q)), dims, label_law(n, p))
            second = recombine(rho, dims, label_law(n, pq))
            err = float(np.linalg.norm(first-second))
            assert err < TOL
            max_semigroup_error = max(max_semigroup_error, err)
            product_marginals = partition_product(rho, dims, tuple((i,) for i in range(n)))
            commutator = rho @ product_marginals - product_marginals @ rho
            max_noncommutativity = max(max_noncommutativity, float(np.linalg.norm(commutator)))
    assert max_noncommutativity > 1e-3
    return {"status": "passed", "arithmetic": "numpy complex128 / eigvalsh",
            "seed": SEED, "tolerance": TOL, "states": 24, "channel_checks": count,
            "semigroup_matrix_checks": 24,
            "max_trace_error": max_trace_error,
            "max_marginal_frobenius_error": max_marginal_error,
            "max_semigroup_frobenius_error": max_semigroup_error,
            "max_entropy_bound_excess": max_entropy_bound_excess,
            "max_commutator_norm_rho_product_marginals": max_noncommutativity,
            "rows": rows}


def rare_checks():
    mp.mp.dps = 110
    epsilons = ("1e-2", "1e-5", "1e-10", "1e-20", "1e-50")
    rows = []
    count = 0
    for n in (3, 4, 6):
        laws = [(f"fixed_{m}", fixed_block_law(n, m)) for m in range(1, n+1)]
        laws += [(f"uniform_{m}", uniform_label_law(n, m)) for m in (2, 4, 8)]
        for name, law in laws:
            target = mp_fraction(exchangeable_coefficient(n, law))
            coeff = rare_coefficients(n, law)
            values = []
            first_error = None
            last_error = None
            for e in epsilons:
                ratio = rare_ratio(n, law, e, coeff)
                err = abs(target-ratio)
                assert ratio >= -mp.mpf("1e-50")
                assert ratio <= target + mp.mpf("1e-50")
                probabilities = rare_output_probabilities(n, law, e, coeff)
                assert abs(sum(probabilities)-1) < mp.mpf("1e-90")
                for i in range(n):
                    marginal_one = sum(x for mask, x in enumerate(probabilities) if mask & (1 << i))
                    assert abs(marginal_one-mp.mpf(e)) < mp.mpf("1e-90")
                if first_error is None:
                    first_error = err
                last_error = err
                values.append({"epsilon": e, "ratio": mp.nstr(ratio, 45),
                               "absolute_gap": mp.nstr(target-ratio, 35)})
                count += 1
            assert last_error < first_error or last_error < mp.mpf("1e-50")
            rows.append({"n": n, "law": name,
                         "sharp_coefficient_exact": str(exchangeable_coefficient(n, law)),
                         "values": values})
    return {"status": "passed", "arithmetic": "mpmath", "decimal_precision": mp.mp.dps,
            "local_dimension": 2, "entropy_convention": "natural logarithms",
            "ratio_checks": count, "rows": rows}


def pure_checks():
    """Focused diagnostics for the stronger pure-input minimax coefficient.

    The channel still preserves every marginal on every input, including mixed
    inputs.  Only the supremum being estimated is restricted to pure states.
    The universal lower bound via the adjoint vacuum effect is analytic; these
    checks test its explicit routing upper bound and weak-GHZ sharpness family.
    """
    rng = np.random.default_rng(SEED + 1)
    count = 0
    max_excess = 0.0
    max_symmetry_error = 0.0
    min_concavity_slack = 0.0
    rows = []
    for dims in ((2, 2), (2, 2, 2), (2, 3, 2), (2, 2, 2, 2)):
        n, d = len(dims), math.prod(dims)
        for trial in range(3):
            rho = random_state(rng, d, 1)
            tc = total_correlation(rho, dims)
            assert tc > 1e-5 and abs(entropy(rho)) < TOL
            avg = []
            for k in range(n + 1):
                vals = [entropy(partial_trace(rho, dims, subset))
                        for subset in combinations(range(n), k)]
                avg.append(sum(vals) / len(vals))
            symmetry = max(abs(avg[k]-avg[n-k]) for k in range(n+1))
            slack = min(2*avg[k]-avg[k-1]-avg[k+1] for k in range(1, n))
            assert symmetry < TOL and slack > -TOL
            assert all(a >= avg[1]-TOL for a in avg[1:n])
            max_symmetry_error = max(max_symmetry_error, symmetry)
            min_concavity_slack = min(min_concavity_slack, slack)
            for m in range(1, n + 1):
                out = recombine(rho, dims, fixed_block_law(n, m))
                target = Fraction(1) if m == 1 else Fraction(n-m, n)
                ratio = total_correlation(out, dims) / tc
                excess = ratio-float(target)
                assert ratio > -TOL and excess < TOL
                if m == 1:
                    assert np.linalg.norm(out-rho) < TOL
                for i in range(n):
                    assert np.linalg.norm(partial_trace(out, dims, (i,))
                                          - partial_trace(rho, dims, (i,))) < TOL
                max_excess = max(max_excess, excess)
                rows.append({"dims": list(dims), "trial": trial, "m": m,
                             "input_TC": tc, "output_ratio": ratio,
                             "sharp_coefficient_exact": str(target)})
                count += 1
    mp.mp.dps = 110
    ghz_rows = []
    ghz_count = 0
    for n in (3, 4, 6):
        for m in range(2, n+1):
            law = fixed_block_law(n, m)
            assert all(len(pi) >= 2 for pi in law)
            coeff = rare_coefficients(n, law)
            target = Fraction(n-m, n)
            vals = []
            errors = []
            for epsilon in ("1e-2", "1e-5", "1e-10", "1e-20", "1e-50"):
                # Every block is proper, so the output of the pure weak-GHZ
                # state is exactly the diagonal rare-common-bit output.
                # Its input total correlation is n*h(epsilon), not (n-1)*h.
                ratio = mp.mpf(n-1)/n * rare_ratio(n, law, epsilon, coeff)
                gap = mp_fraction(target)-ratio
                assert gap >= -mp.mpf("1e-50") and ratio >= -mp.mpf("1e-50")
                errors.append(abs(gap))
                vals.append({"epsilon": epsilon, "ratio": mp.nstr(ratio, 45),
                             "absolute_gap": mp.nstr(gap, 35)})
                ghz_count += 1
            assert errors[-1] < errors[0] or errors[-1] < mp.mpf("1e-50")
            ghz_rows.append({"n": n, "m": m,
                             "sharp_coefficient_exact": str(target), "values": vals})
    # Check the proper-marginal reduction using actual coherent density
    # matrices, independently of the high-precision diagonal computation.
    coherent_count = 0
    max_coherent_output_error = 0.0
    for n in (3, 4, 5):
        e = 1e-4
        v = np.zeros(2**n, dtype=complex)
        v[0], v[-1] = math.sqrt(1-e), math.sqrt(e)
        rho = np.outer(v, v.conj())
        for m in range(2, n+1):
            law = fixed_block_law(n, m)
            out = recombine(rho, (2,)*n, law)
            # Bit order reversal has no effect because the law is exchangeable.
            probs = rare_output_probabilities(n, law, mp.mpf(str(e)))
            expected = np.diag([float(x) for x in probs])
            err = float(np.linalg.norm(out-expected))
            assert err < TOL
            max_coherent_output_error = max(max_coherent_output_error, err)
            coherent_count += 1
    return {"status": "passed", "scope": "Pure inputs; channels universally preserve marginals",
            "numeric_arithmetic": "numpy complex128 / eigvalsh",
            "high_precision_arithmetic": "mpmath, 110 decimal digits",
            "seed": SEED+1, "pure_random_states": 12,
            "routing_ratio_checks": count, "entropy_sequence_checks": 12,
            "max_entropy_ratio_bound_excess": max_excess,
            "max_entropy_sequence_symmetry_error": max_symmetry_error,
            "min_entropy_sequence_concavity_slack": min_concavity_slack,
            "weak_GHZ_high_precision_ratio_checks": ghz_count,
            "coherent_vs_diagonal_output_checks": coherent_count,
            "max_coherent_vs_diagonal_output_error": max_coherent_output_error,
            "routing_rows": rows, "weak_GHZ_rows": ghz_rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parents[1] / "results" / "verification.json")
    args = parser.parse_args()
    report = {"purpose": "Supporting finite and numerical verification; not a formal proof",
              "scope_limits": ["Finite partition checks do not prove the general submodular inequality.",
                               "Random density-matrix tests do not prove bounds for all states.",
                               "The lower bound over all channels is an analytic proof in the paper."],
              "environment": {"python": platform.python_version(),
                              "numpy": np.__version__, "mpmath": mp.__version__},
              "exact": exact_checks(), "quantum_numeric": quantum_checks(),
              "rare_bit_high_precision": rare_checks(), "pure_input": pure_checks()}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": "passed", "output": str(args.output),
                      "fixed_block_support_checks": report["exact"]["fixed_block_support_checks"],
                      "occupancy_identities": len(report["exact"]["occupancy_identities"]),
                      "direct_assignment_laws": len(report["exact"]["assignment_enumerations"]),
                      "exact_semigroup_checks": 2*len(report["exact"]["independent_fragmentation_semigroup"]),
                      "quantum_channel_checks": report["quantum_numeric"]["channel_checks"],
                      "quantum_semigroup_checks": report["quantum_numeric"]["semigroup_matrix_checks"],
                      "rare_bit_ratio_checks": report["rare_bit_high_precision"]["ratio_checks"],
                      "pure_routing_ratio_checks": report["pure_input"]["routing_ratio_checks"],
                      "weak_GHZ_ratio_checks": report["pure_input"]["weak_GHZ_high_precision_ratio_checks"],
                      "coherent_GHZ_output_checks": report["pure_input"]["coherent_vs_diagonal_output_checks"]}, indent=2))


if __name__ == "__main__":
    main()
