#!/usr/bin/env python3
"""Independent finite checks of the derivative transfer and forest identity.

The checks do not test a tensor-border-rank lower bound.  They test the
finite identities used to transfer the assumed lower bound, with exact
rational arithmetic.  Contraction error measurements are labeled numerical.
"""

from __future__ import annotations

import itertools
import json
import random
from pathlib import Path

import sympy as sp

from networks import build_network, precision_matrix

OUT = Path(__file__).resolve().parents[1] / "verification" / "transfer.json"


def forest_value(network, weights, eta):
    """Exhaustively sum acyclic edge subsets, with component-root factors."""
    n, edges = network["n"], network["edges"]
    total = sp.S.Zero
    accepted = 0
    for mask in range(1 << len(edges)):
        parent = list(range(n))
        sizes = [1] * n

        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x

        weight = sp.S.One
        valid = True
        for e, (u, v, _, _, _) in enumerate(edges):
            if not ((mask >> e) & 1):
                continue
            a, b = find(u), find(v)
            if a == b:
                valid = False
                break
            parent[a] = b
            sizes[b] += sizes[a]
            weight *= eta * weights[e]
        if valid:
            accepted += 1
            for u in range(n):
                if parent[u] == u:
                    weight *= sizes[u]
            total += weight
    return total, accepted


def verify_forests():
    cases = []
    for kind in ("triangle", "path"):
        network = build_network(1, kind)
        for eta in (sp.Rational(1, 3), sp.Rational(1)):
            weights = [sp.Rational(5 + e % 3, 4) for e in range(len(network["edges"]))]
            exact_sum, accepted = forest_value(network, weights, eta)
            determinant = precision_matrix(network, weights, eta=eta).det()
            assert exact_sum == determinant
            cases.append({"kind": kind, "vertices": network["n"],
                          "edge_subsets": 2 ** len(network["edges"]),
                          "acyclic_subsets": accepted, "eta": str(eta),
                          "value": str(determinant), "status": "passed"})
    return cases


def incidence(n, u, v):
    b = sp.zeros(n, 1)
    b[u] = 1
    b[v] = -1
    return b


def verify_log_gradient():
    """Differentiate the determinant directly in a rank-one probe variable."""
    network = build_network(1)
    weights = [sp.Rational(7 + e % 4, 6) for e in range(len(network["edges"]))]
    eta = sp.Rational(3, 5)
    q = precision_matrix(network, weights, eta=eta)
    g = q.inv(method="DM")
    f0 = q.det(method="domain-ge")
    checks = []
    for e, (u, v, role, _, _) in enumerate(network["edges"]):
        b = incidence(network["n"], u, v)
        # The determinant is affine in this one edge weight, so a unit
        # finite difference equals its derivative, with no numerical limit.
        direct = ((q + eta * b * b.T).det(method="domain-ge") - f0) / f0
        inverse_formula = eta * (g[u, u] + g[v, v] - 2 * g[u, v])
        assert direct == inverse_formula
        checks.append({"edge": e, "role": role, "normalized_derivative": str(direct)})
    return {"vertices": network["n"], "eta": str(eta),
            "edge_derivatives_checked": len(checks), "status": "passed", "values": checks}


def _square_det_from_edges(size, diagonal, chosen, eta):
    q = sp.eye(size) * diagonal
    for u, v in chosen:
        q[u, u] += eta
        q[v, v] += eta
        q[u, v] -= eta
        q[v, u] -= eta
    return q.det(method="domain-ge")


def verify_scalar_mixed_tensor(m=2):
    """Recover log-gradient mixed terms by exact determinant differences.

    This deliberately does not use the inverse differentiation formula:
    multiaffinity in each rank-one edge weight permits exact finite
    differences, followed by the scalar quotient derivative identity.
    """
    d = 4 * m - 1
    eta = sp.Rational(3, 7)
    size = 3 * m
    f0 = sp.Integer(d) ** size
    cache = {}

    def val(edge_list):
        key = tuple(sorted(tuple(sorted(e)) for e in edge_list))
        if key not in cache:
            cache[key] = _square_det_from_edges(size, d, key, eta)
        return cache[key]

    checks = 0
    nonzero = 0
    for i, j, jj, k, ii, kk in itertools.product(range(m), repeat=6):
        ex = (i, m + j)
        ey = (m + jj, 2 * m + k)
        ez = (ii, 2 * m + kk)
        fx, fy, fz = [val([e]) - f0 for e in (ex, ey, ez)]
        fxy = val([ex, ey]) - val([ex]) - val([ey]) + f0
        fxz = val([ex, ez]) - val([ex]) - val([ez]) + f0
        fyz = val([ey, ez]) - val([ey]) - val([ez]) + f0
        fxyz = (val([ex, ey, ez]) - val([ex, ey]) - val([ex, ez])
                - val([ey, ez]) + val([ex]) + val([ey]) + val([ez]) - f0)
        mixed = sp.cancel(fxyz / f0 - (fxy * fz + fxz * fy + fyz * fx) / f0**2
                          + 2 * fx * fy * fz / f0**3)
        expected = -2 * eta**3 / d**3 if (i == ii and j == jj and k == kk) else 0
        assert mixed == expected, (i, j, jj, k, ii, kk, mixed, expected)
        checks += 1
        nonzero += int(mixed != 0)
    return {"m": m, "contracted_order": size, "cluster_mass": d,
            "eta": str(eta), "tensor_entries_checked": checks,
            "nonzero_entries": nonzero, "expected_nonzero_entries": m**3,
            "nonzero_coefficient": str(-2 * eta**3 / d**3),
            "exact_dense_determinants": len(cache), "status": "passed"}


def rational_limit_at_infinity(expr, t):
    num, den = sp.cancel(expr).as_numer_denom()
    p, q = sp.Poly(num, t), sp.Poly(den, t)
    if p.is_zero or p.degree() < q.degree():
        return sp.S.Zero
    if p.degree() == q.degree():
        return sp.cancel(p.LC() / q.LC())
    raise AssertionError("unexpected divergent rational limit")


def verify_symbolic_contraction():
    """Use the actual seven-vertex incidence tree, including its port order."""
    network = build_network(2)
    cluster = network["clusters"]["A", 0]
    local = {v: i for i, v in enumerate(cluster)}
    t = sp.Symbol("t", positive=True)
    eta = sp.Rational(3, 7)
    q = sp.eye(len(cluster))
    for u, v, role, _, _ in network["edges"]:
        if role == "tree" and u in local and v in local:
            b = incidence(len(cluster), local[u], local[v])
            q += eta * t * b * b.T
    inverse = q.inv(method="DM")
    limit = inverse.applyfunc(lambda e: rational_limit_at_infinity(e, t))
    assert limit == sp.ones(7, 7) / 7
    assert (q * inverse).applyfunc(sp.cancel) == sp.eye(7)
    numerical = []
    for tv in (1, 10, 100, 1000):
        actual = inverse.subs(t, tv)
        maximum = max(abs(actual[i, j] - limit[i, j]) for i in range(7) for j in range(7))
        numerical.append({"tree_conductance": tv, "max_entry_error": float(maximum)})
    return {"tree_vertices": 7, "symbolic_entries_checked": 49,
            "inverse_identity_exact": True, "limit_entry": "1/7",
            "limit_computation": "exact polynomial leading coefficients",
            "convergence_illustration": numerical, "status": "passed"}


def verify_actual_covariance_mixed():
    """Check full 42-vertex matrix derivatives at finite contraction scales."""
    network = build_network(2)
    n = network["n"]
    eta = sp.Rational(3, 7)
    m, d = 2, 7
    ab = network["external_edges"]["AB"]
    bc = network["external_edges"]["BC"]
    ca = network["external_edges"]["CA"]
    results = []
    for tv in (1, 10, 100):
        weights = [sp.Integer(tv) if e[2] == "tree" else sp.S.Zero for e in network["edges"]]
        q = precision_matrix(network, weights, eta=eta)
        g = q.inv(method="DM")
        ub, vb = {}, {}
        for i, j in itertools.product(range(m), repeat=2):
            u, v = network["edges"][ab[i][j]][:2]
            ub[i, j] = g[:, u] - g[:, v]
            u, v = network["edges"][bc[i][j]][:2]
            vb[i, j] = g[:, u] - g[:, v]
        max_cov, max_scalar = sp.S.Zero, sp.S.Zero
        zero_diag_checked = 0
        for i, j, jj, k in itertools.product(range(m), repeat=4):
            ux, uy = ub[i, j], vb[jj, k]
            px, qx = network["edges"][ab[i][j]][:2]
            inner = uy[px] - uy[qx]
            for ii, kk in itertools.product(range(m), repeat=2):
                a, c = network["roots"]["A", ii], network["roots"]["C", kk]
                value = eta**2 * inner * (ux[a] * uy[c] + uy[a] * ux[c])
                target = eta**2 / d**3 if (i == ii and j == jj and k == kk) else 0
                max_cov = max(max_cov, abs(value - target))
                # Actual AC probe is stored as the CA-oriented edge (kk,ii).
                zp, zq = network["edges"][ca[kk][ii]][:2]
                diagonal_a = 2 * eta**2 * inner * ux[zq] * uy[zq]
                diagonal_c = 2 * eta**2 * inner * ux[zp] * uy[zp]
                assert diagonal_a == 0 and diagonal_c == 0
                zero_diag_checked += 2
                scalar = 2 * eta**3 * inner * (ux[zp] - ux[zq]) * (uy[zp] - uy[zq])
                starget = -2 * eta**3 / d**3 if (i == ii and j == jj and k == kk) else 0
                max_scalar = max(max_scalar, abs(scalar - starget))
                if target == 0:
                    assert value == 0 and scalar == 0
        results.append({"tree_conductance": tv,
                        "covariance_tensor_entries": m**6,
                        "probe_tensor_entries": m**6,
                        "zero_diagonal_terms_checked": zero_diag_checked,
                        "max_covariance_error_to_limit": float(max_cov),
                        "max_scalar_error_to_limit": float(max_scalar)})
    assert results[-1]["max_covariance_error_to_limit"] < results[0]["max_covariance_error_to_limit"]
    assert results[-1]["max_scalar_error_to_limit"] < results[0]["max_scalar_error_to_limit"]
    return {"vertices": n, "eta": str(eta), "status": "passed",
            "note": "Exact rational derivatives at finite t; displayed limit errors are decimal illustrations.",
            "instances": results}


def verify_quotient_jets():
    rng = random.Random(9128)
    u, v = sp.symbols("u v")
    for _ in range(24):
        a = [sp.Rational(rng.randint(-7, 7), rng.randint(1, 5)) for _ in range(4)]
        b = [sp.Rational(rng.randint(-7, 7), rng.randint(1, 5)) for _ in range(4)]
        if b[0] == 0:
            b[0] = sp.Rational(2, 3)
        q0 = a[0] / b[0]
        qx = (a[1] - q0 * b[1]) / b[0]
        qy = (a[2] - q0 * b[2]) / b[0]
        qxy = (a[3] - q0 * b[3] - qx * b[2] - qy * b[1]) / b[0]
        quotient = (a[0] + a[1]*u + a[2]*v + a[3]*u*v) / (b[0] + b[1]*u + b[2]*v + b[3]*u*v)
        direct = sp.diff(quotient, u, v).subs({u: 0, v: 0})
        assert sp.cancel(qxy - direct) == 0
    return {"exact_quotient_jets": 24, "status": "passed"}


def verify_neumann_bounds():
    network = build_network(1)
    weights = [sp.Rational(3, 2)] * len(network["edges"])
    eta = sp.Rational(1, 2)
    q = precision_matrix(network, weights, eta=eta)
    n = network["n"]
    kappa = 1 + 12 * eta
    rho = 1 - 1 / kappa
    r = sp.eye(n) - q / kappa
    assert min(r) >= 0
    assert r * sp.ones(n, 1) == rho * sp.ones(n, 1)
    power = sp.eye(n)
    partial = sp.zeros(n)
    for _ in range(4):
        partial += power / kappa
        power = power * r
    assert min(partial) >= 0
    assert partial * sp.ones(n, 1) == (1 - rho**4) * sp.ones(n, 1)
    remainder = q.inv(method="DM") - partial
    assert min(remainder) >= 0
    assert remainder * sp.ones(n, 1) == rho**4 * sp.ones(n, 1)
    return {"vertices": n, "iterations": 4, "kappa": str(kappa),
            "rho": str(rho), "exact_remainder_infinity_norm": str(rho**4), "status": "passed"}


def main():
    result = {"forest_identity": verify_forests(),
              "determinant_gradient": verify_log_gradient(),
              "scalar_tensor": verify_scalar_mixed_tensor(),
              "symbolic_contraction": verify_symbolic_contraction(),
              "actual_network_mixed_derivatives": verify_actual_covariance_mixed(),
              "division_gate_identity": verify_quotient_jets(),
              "neumann_invariants": verify_neumann_bounds(),
              "status": "all passed",
              "scope": "Finite identities only; no imported border-rank or global asymptotic theorem is tested."}
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "output": str(OUT),
                      "scalar_tensor_entries": result["scalar_tensor"]["tensor_entries_checked"],
                      "symbolic_tree_entries": 49}, indent=2))


if __name__ == "__main__":
    main()
