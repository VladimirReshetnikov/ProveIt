#!/usr/bin/env python3
"""Independent checks for critical_ising_locality.tex.

The finite combinatorial and polynomial checks are exact.  Quadrature is an
illustration/check of the Gaussian asymptotic, not a proof of the theorem.
Run from any directory; results are saved beside the manuscripts.
"""
from __future__ import annotations

import csv
import json
import math
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.integrate import quad

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "verification"
OUT.mkdir(exist_ok=True)


def sphere(d: int, radius: int) -> list[tuple[int, ...]]:
    vertices = [(a,) for a in range(d)]
    for _ in range(1, radius):
        vertices = [v + (a,) for v in vertices for a in range(d - 1)]
    return vertices


def sphere_distance_histogram(d: int, radius: int) -> Counter:
    """Enumerate ordered pairs of actual rooted-tree vertices, independently
    of the closed formula in the paper."""
    vertices = sphere(d, radius)
    hist = Counter()
    for u in vertices:
        for v in vertices:
            lcp = 0
            for a, b in zip(u, v):
                if a != b:
                    break
                lcp += 1
            hist[radius - lcp] += 1  # half the graph distance
    return hist


def variance_formula(d: int, radius: int, q: F) -> F:
    b = d - 1
    return F(d, b) * (
        1 + q**radius + F(b - 1, b) * sum(q**j for j in range(1, radius))
    )


def exact_checks() -> dict:
    cases = [(d, r) for d in range(3, 7) for r in range(1, 4)]
    cases += [(3, r) for r in range(4, 7)]
    q_values = [F(0), F(1, 5), F(1, 2), F(3, 4), F(1)]
    sphere_checks = 0
    ordered_pairs = 0
    for d, r in cases:
        b = d - 1
        hist = sphere_distance_histogram(d, r)
        ordered_pairs += sum(hist.values())
        assert sum(hist.values()) == (d * b ** (r - 1)) ** 2
        for q in q_values:
            brute = F(1, b**r) * sum(count * (q / b) ** j for j, count in hist.items())
            assert brute == variance_formula(d, r, q)
            if q == 1:
                L = F((b - 1) * r + b + 1, b)
                assert brute == F(d, b) * L
            sphere_checks += 1

    t = sp.Symbol("t")
    polynomial_checks = 0
    for b in range(2, 9):
        # Normalized sphere-polynomial recurrence, including exceptional r=2.
        polynomials = [sp.Integer(1), 2 * t, 4 * t**2 - sp.Rational(b + 1, b)]
        for r in range(2, 18):
            polynomials.append(sp.expand(2 * t * polynomials[r] - polynomials[r - 1]))
        for r in range(1, 19):
            alternative = sp.Rational(b - 1, b) * sp.chebyshevu(r, t) + sp.Rational(2, b) * sp.chebyshevt(r, t)
            assert sp.expand(polynomials[r] - alternative) == 0
            endpoint = sp.Rational((b - 1) * r + b + 1, b)
            assert sp.simplify(alternative.subs(t, 1) - endpoint) == 0
            polynomial_checks += 1

    c, L = sp.symbols("c L", positive=True)
    delta = c * (3 - 2 * sp.sqrt(2)) / L
    # Verify the exact positive root of L*t^2+2*sqrt(c*L)*t-c=0.
    root = sp.sqrt(c / L) * (sp.sqrt(2) - 1)
    assert sp.simplify(root**2 - delta) == 0
    assert sp.simplify(L * root**2 + 2 * sp.sqrt(c * L) * root - c) == 0
    return {
        "sphere_variance_exact_cases": sphere_checks,
        "ordered_pairs_enumerated": ordered_pairs,
        "chebyshev_recurrence_exact_cases": polynomial_checks,
        "critical_quadratic_root": "exact symbolic identity passed",
    }


def gaussian_coefficients(d: int, max_r: int) -> np.ndarray:
    b = d - 1
    K = 2 * b * math.sqrt(d * (b - 1)) / math.pi

    def smooth_f(theta: float) -> float:
        return math.cos(theta / 2) / (d*d - 4*b*math.cos(theta)**2)

    sine_coeff = [0.0]
    for r in range(1, max_r + 2):
        v, _ = quad(smooth_f, 0, math.pi, weight="sin", wvar=r,
                    epsabs=2e-13, epsrel=2e-13, limit=150)
        sine_coeff.append(v)

    def constant_integrand(theta: float) -> float:
        return (4*d*math.sqrt(b*(b-1))/math.pi
                * math.sin(theta/2)*math.cos(theta/2)**2
                / (d*d-4*b*math.cos(theta)**2))

    a0, _ = quad(constant_integrand, 0, math.pi, epsabs=2e-13, epsrel=2e-13)
    return np.array([a0] + [K*(sine_coeff[r+1]-sine_coeff[r-1]/b)
                            for r in range(1, max_r+1)])


def numerical_checks_and_data() -> tuple[list[dict], dict]:
    rows = []
    for d in (3, 4, 6):
        coeffs = gaussian_coefficients(d, 1024)
        errors = 1 - np.cumsum(coeffs**2)
        C = 4*d / (math.pi**2*(d-2))
        expected_coefficient = 2/math.pi * math.sqrt(d/(d-2))
        # The theorem is asymptotic; finite-R corrections are O(1/R).
        assert abs(1024*coeffs[1024]/expected_coefficient - 1) < 0.005
        assert errors[1024] > 0
        assert abs(1024*errors[1024]/C - 1) < 0.005
        for R in (8, 16, 32, 64, 128, 256, 512, 1024):
            rows.append({"d": d, "radius": R,
                         "gaussian_error_numerical": float(errors[R]),
                         "radius_times_error": float(R*errors[R]),
                         "predicted_limit": C})

    checked = 0
    a = 3 - 2*math.sqrt(2)
    for d in range(3, 12):
        b, c = d-1, d/(d-1)
        for r in range(1, 81):
            L = ((b-1)*r + b+1)/b
            for q in (0.001, 0.1, 0.5, 0.9, 0.99, 1.0):
                m = c*q**(r/2)
                V = float(variance_formula(d, r, F(str(q))))
                exact_lower = (m/(math.sqrt(V+m*L)+math.sqrt(V)))**2
                simple_lower = c*a*q**r/L
                assert exact_lower + 1e-15 >= simple_lower
                checked += 1
    return rows, {"near_critical_numeric_comparisons": checked,
                  "gaussian_asymptotic_dimensions": [3, 4, 6],
                  "gaussian_max_radius": 1024,
                  "gaussian_validation": "quadrature; not a proof"}


def plot_bounds(rows: list[dict]) -> None:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    figdir = ROOT / "figures"
    figdir.mkdir(exist_ok=True)
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                         "axes.spines.top": False, "axes.spines.right": False})
    fig, axes = plt.subplots(1, 2, figsize=(10.6, 4.0), constrained_layout=True)
    R = np.arange(1, 1001)
    a = 3-2*math.sqrt(2)
    for q, color in [(1.0,"#173f5f"),(0.999,"#237e8c"),(0.99,"#cf7d30")]:
        y = 3*a*q**(2*R+1)/(2*(R+2))
        axes[0].loglog(R, y, color=color, label=f"q = {q:g}")
    axes[0].set(xlabel="Local radius R", ylabel="Proved lower bound",
                title="Binary Ising: coding-radius tail (d = 3)", ylim=(1e-7, 0.2))
    axes[0].legend(frameon=False)
    axes[0].grid(alpha=.17, which="both")
    for d,color in [(3,"#173f5f"),(4,"#237e8c"),(6,"#cf7d30")]:
        ds=[row for row in rows if row["d"]==d]
        xs=[row["radius"] for row in ds]
        ys=[row["radius_times_error"] for row in ds]
        axes[1].semilogx(xs,ys,"o-",color=color,label=f"d = {d}")
        axes[1].axhline(ds[0]["predicted_limit"],color=color,ls="--",lw=1)
    axes[1].set(xlabel="Truncation radius R", ylabel="R times mean-square error",
                title="Gaussian comparison: numerical check")
    axes[1].legend(frameon=False)
    axes[1].grid(alpha=.17)
    fig.savefig(figdir/"ising_locality_bounds.pdf")
    fig.savefig(figdir/"ising_locality_bounds.png",dpi=180)
    plt.close(fig)


def main() -> None:
    exact=exact_checks()
    rows,numeric=numerical_checks_and_data()
    plot_bounds(rows)
    result={"status":"PASS", "exact_checks":exact,"numerical_checks":numeric,
            "scope":"Finite algebraic checks and illustrative numerical asymptotics; proofs are in the manuscript."}
    (OUT/"ising_verification.json").write_text(json.dumps(result,indent=2)+"\n")
    with (OUT/"gaussian_truncation.csv").open("w",newline="") as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]))
        writer.writeheader();writer.writerows(rows)
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
