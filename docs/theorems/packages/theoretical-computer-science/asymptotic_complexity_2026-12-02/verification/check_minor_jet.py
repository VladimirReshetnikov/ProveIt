#!/usr/bin/env python3
"""Independent exact checks for a Gaussian logdet graph-minor third-jet transfer.

This is a finite algebraic reference check, not an implementation of the
asymptotically fast matrix multiplication algorithm or a formal proof.

Run: python3 verification/check_minor_jet.py
Requires Python 3 and SymPy. A JSON report is written beside this script.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import product
from pathlib import Path
import json
import sympy as sp


@dataclass(frozen=True)
class Direction:
    family: str
    copy: int
    i: int
    j: int
    edge: tuple[int, int]


def laplacian_edge(n: int, edge: tuple[int, int]) -> sp.Matrix:
    u, v = edge
    b = sp.zeros(n, 1)
    b[u], b[v] = 1, -1
    return b * b.T


def incidence(n: int, edge: tuple[int, int]) -> sp.Matrix:
    u, v = edge
    b = sp.zeros(n, 1)
    b[u], b[v] = 1, -1
    return b


def build_model(mass_copies):
    """Use disjoint path branch sets and intentionally nonuniform edge ports."""
    groups = []
    branches = []
    internal = []
    cursor = 0
    for masses in mass_copies:
        one = []
        for part in masses:
            gs = []
            for mu in part:
                vertices = tuple(range(cursor, cursor + mu))
                cursor += mu
                branches.append(vertices)
                gs.append(vertices)
                internal.extend(zip(vertices, vertices[1:]))
            one.append(gs)
        groups.append(one)

    directions = {"X": [], "Y": [], "Z": []}
    for c, (aa, bb, cc) in enumerate(groups):
        for i, a in enumerate(aa):
            for j, b in enumerate(bb):
                edge = (a[(j + 1) % len(a)], b[(i + 1) % len(b)])
                directions["X"].append(Direction("X", c, i, j, edge))
        for j, b in enumerate(bb):
            for k, cset in enumerate(cc):
                edge = (b[k % len(b)], cset[(j + 1) % len(cset)])
                directions["Y"].append(Direction("Y", c, j, k, edge))
        for i, a in enumerate(aa):
            for k, cset in enumerate(cc):
                edge = (a[k % len(a)], cset[i % len(cset)])
                directions["Z"].append(Direction("Z", c, i, k, edge))

    selected = {tuple(sorted(e)) for e in internal}
    selected |= {tuple(sorted(d.edge)) for ds in directions.values() for d in ds}
    # The ambient graph contains unused edges. Their conductances are set to
    # zero at the specialization center, exactly as required for edge deletion.
    extras = []
    for u in range(cursor):
        for v in range(u + 1, cursor):
            if (u, v) not in selected and (u + 2 * v) % 5 == 0:
                extras.append((u, v))
    return cursor, groups, branches, tuple(internal), directions, tuple(extras)


def inverse_at_center(n, branches, eta, t):
    """Invert separate branch blocks; all crossing and extra weights are zero."""
    result = sp.zeros(n)
    for branch in branches:
        mu = len(branch)
        q = sp.eye(mu)
        for j in range(mu - 1):
            q += eta * t * laplacian_edge(mu, (j, j + 1))
        inv = q.inv()
        for a, u in enumerate(branch):
            for b, v in enumerate(branch):
                result[u, v] = inv[a, b]
    return result


def compressed_inverse(n, branches):
    result = sp.zeros(n)
    for branch in branches:
        for u in branch:
            for v in branch:
                result[u, v] = sp.Rational(1, len(branch))
    return result


def mixed_entry(resolvent, eta, x, y, z):
    """D_X D_Y D_Z logdet for three rank-one Laplacian directions."""
    n = resolvent.rows
    bx, by, bz = (incidence(n, d.edge) for d in (x, y, z))
    xy = (bx.T * resolvent * by)[0]
    yz = (by.T * resolvent * bz)[0]
    zx = (bz.T * resolvent * bx)[0]
    return sp.factor(2 * eta**3 * xy * yz * zx)


def expected_entry(mass_copies, eta, x, y, z):
    if not (x.copy == y.copy == z.copy):
        return sp.S.Zero
    if not (x.i == z.i and x.j == y.i and y.j == z.j):
        return sp.S.Zero
    a, b, c = mass_copies[x.copy]
    return -2 * eta**3 / (a[x.i] * b[x.j] * c[y.j])


def exact_tensor_test(mass_copies, name):
    eta = sp.Rational(3, 7)
    t = sp.Symbol("t", positive=True)
    n, groups, branches, internal, ds, extras = build_model(mass_copies)
    resolvent = inverse_at_center(n, branches, eta, t)
    projected = compressed_inverse(n, branches)
    q = sp.eye(n)
    for e in internal:
        q += eta * t * laplacian_edge(n, e)
    assert sp.simplify(q * resolvent) == sp.eye(n)
    # Put every deleted edge in the original affine matrix and specialize it.
    deletion_symbols = sp.symbols(f"deleted_0:{len(extras)}")
    ambient = q.copy()
    for e, v in zip(extras, deletion_symbols):
        ambient += eta * v * laplacian_edge(n, e)
    assert ambient.subs({v: 0 for v in deletion_symbols}) == q

    checked = nonzero = cross_copy_zeros = 0
    exact_values = []
    for x, y, z in product(ds["X"], ds["Y"], ds["Z"]):
        actual = mixed_entry(resolvent, eta, x, y, z)
        target = sp.factor(expected_entry(mass_copies, eta, x, y, z))
        assert sp.simplify(mixed_entry(projected, eta, x, y, z) - target) == 0
        assert sp.simplify(sp.limit(actual, t, sp.oo) - target) == 0
        checked += 1
        nonzero += target != 0
        cross_copy_zeros += not (x.copy == y.copy == z.copy)
        exact_values.append((actual, target))

        if target != 0:
            # An entirely rational diagonal change of coordinates removes the
            # unequal branch masses: one mass is assigned to each input leg.
            a, b, c = mass_copies[x.copy]
            scaled = target * a[x.i] * b[y.i] * c[z.j]
            assert sp.simplify(scaled + 2 * eta**3) == 0

    convergence = []
    for value in (1, 4, 16, 64, 256, 1024):
        max_error = max(abs(sp.N(f.subs(t, value) - g, 35)) for f, g in exact_values)
        convergence.append({"internal_weight": value, "maximum_absolute_error": float(max_error)})
    assert convergence[-1]["maximum_absolute_error"] < convergence[0]["maximum_absolute_error"]

    # Some selected edges use different ports of the same branch set. This
    # guards against accidentally checking only star-minor models with one port.
    port_sets = []
    for branch in branches:
        ports = {v for dirs in ds.values() for d in dirs for v in d.edge if v in branch}
        port_sets.append(len(ports))
    assert max(port_sets) >= 2
    return {
        "name": name,
        "vertices": n,
        "branch_masses": mass_copies,
        "internal_tree_edges": len(internal),
        "selected_crossing_edges": sum(map(len, ds.values())),
        "extra_edges_deleted": len(extras),
        "mixed_tensor_entries_checked": checked,
        "nonzero_limit_entries": int(nonzero),
        "cross_copy_entries_vanishing": int(cross_copy_zeros),
        "maximum_distinct_ports_in_one_branch": max(port_sets),
        "rational_mass_rescaling": "PASS",
        "exact_symbolic_limits": "PASS",
        "finite_weight_convergence": convergence,
    }


def direct_logdet_derivative_test():
    """Independently differentiate log(det Q), not the resolvent formula."""
    masses = [([2], [3], [1])]
    eta = sp.Rational(2, 5)
    n, groups, branches, internal, ds, extras = build_model(masses)
    q = sp.eye(n)
    for e in internal:
        q += 3 * eta * laplacian_edge(n, e)
    x, y, z = sp.symbols("x y z")
    varying = q.copy()
    selected = [ds[f][0] for f in ("X", "Y", "Z")]
    for var, d in zip((x, y, z), selected):
        varying += eta * var * laplacian_edge(n, d.edge)
    determinant = sp.Poly(varying.det(), x, y, z)
    a = determinant.coeff_monomial(1)
    bx = determinant.coeff_monomial(x)
    by = determinant.coeff_monomial(y)
    bz = determinant.coeff_monomial(z)
    bxy = determinant.coeff_monomial(x * y)
    bxz = determinant.coeff_monomial(x * z)
    byz = determinant.coeff_monomial(y * z)
    bxyz = determinant.coeff_monomial(x * y * z)
    # Coefficient xyz in log(a + r), from the finite Taylor identity.
    independent = sp.factor(bxyz / a - (bxy * bz + bxz * by + byz * bx) / a**2 + 2 * bx * by * bz / a**3)
    via_trace = mixed_entry(q.inv(), eta, *selected)
    assert sp.simplify(independent - via_trace) == 0
    return {"name": "direct determinant Taylor check", "third_derivative": str(independent), "status": "PASS"}


def main():
    tests = [
        exact_tensor_test([([1, 2], [2, 3], [1, 2])], "unequal-mass K222 minor with arbitrary ports"),
        exact_tensor_test([([1], [2], [3]), ([2], [1], [2])], "two disjoint triangle minors and a deleted ambient connection"),
        direct_logdet_derivative_test(),
    ]
    report = {
        "status": "PASS",
        "sympy_version": sp.__version__,
        "scope": "Finite exact reference checks for the graph-minor third-derivative identity; no asymptotic-backend benchmark or formal verification claim.",
        "tests": tests,
    }
    target = Path(__file__).with_name("minor_jet_results.json")
    target.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
