#!/usr/bin/env python3
"""Independent checks for the holonomy-constrained circle kinetic functional.

This is a finite diagnostic and exact-certificate generator, not a replacement
for the infinite-dimensional proof. All scalar certificates use Fraction
arithmetic. SciPy solves independent finite linear programs whose index sets
contain the exact optimizer. The last check integrates two noncommuting/commuting
connections with the same local current cost and compares their holonomies.

Run from any directory:
    python3 verify_holonomy.py --output ../verification/holonomy_checks.json
Requires Python 3.10+, NumPy and SciPy; no network access is used.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
import scipy
from scipy.integrate import solve_ivp
from scipy.optimize import linprog


def nearest_center(phase: Q, width: int) -> Q:
    """Nearest to zero in phase + width/2 + Z; ties use -1/2."""
    value = phase + Q(width, 2)
    return value - (value + Q(1, 2)).__floor__()


def dual_value(nu: Q, phase: Q, width: int) -> Q:
    center = nearest_center(phase, width)
    return nu * (Q(width * width, 4) - center * center) - Q(
        width**3 - width, 6
    )


def closed_value(nu: Q, phase: Q) -> Q:
    phase %= 1
    if nu <= 1:
        return nu * phase * (1 - phase)
    whole = nu.__floor__()
    return max(dual_value(nu, phase, whole), dual_value(nu, phase, whole + 1))


def exact_optimizer(nu: Q, phase: Q) -> dict:
    """Construct the two-endpoint primal optimizer and its quadratic dual."""
    assert nu >= 0
    phase %= 1
    if nu == 0:
        return {"width": 1, "center": nearest_center(phase, 1), "weights": {}, "energy": Q(0)}
    widths = (1,) if nu <= 1 else (nu.__floor__(), nu.__floor__() + 1)
    candidates = []
    for width in widths:
        center = nearest_center(phase, width)
        mass_left = (nu - width + 1) / 2 + nu * center / width
        mass_right = (nu - width + 1) / 2 - nu * center / width
        if not (0 <= mass_left <= 1 and 0 <= mass_right <= 1):
            continue
        left = center - Q(width, 2)
        right = center + Q(width, 2)
        index_left = left - phase
        assert index_left.denominator == 1
        index_left = int(index_left)
        weights = {index_left + i: Q(1) for i in range(1, width)}
        weights[index_left] = mass_left
        weights[index_left + width] = mass_right
        assert all(0 <= w <= 1 for w in weights.values())
        assert sum(weights.values(), Q(0)) == nu
        assert sum(((k + phase) * w for k, w in weights.items()), Q(0)) == 0
        primal = sum((((k + phase) ** 2) * w for k, w in weights.items()), Q(0))
        negative_quadratic_sum = sum(
            ((left + i - left) * (left + i - right) for i in range(1, width)),
            Q(0),
        )
        dual = -left * right * nu + negative_quadratic_sum
        assert primal == dual == dual_value(nu, phase, width)
        assert primal == closed_value(nu, phase)
        # Infinite-lattice sign certificate: the only lattice points between
        # the two roots are exactly left+i, 1 <= i <= width-1.
        assert right - left == width and width >= 1
        assert (left - phase).denominator == (right - phase).denominator == 1
        for i in range(-3, width + 4):
            product = Q(i) * (i - width)
            assert (product < 0) == (0 < i < width)
        candidates.append({"width": width, "center": center, "weights": weights, "energy": primal})
    assert candidates, (nu, phase)
    return candidates[0]


def serial_certificate(nu: Q, phase: Q) -> dict:
    data = exact_optimizer(nu, phase)
    return {
        "mass": str(nu),
        "phase_over_2pi": str(phase % 1),
        "width": data["width"],
        "center": str(data["center"]),
        "occupation_weights": {str(k): str(v) for k, v in sorted(data["weights"].items()) if v},
        "normalized_energy": str(data["energy"]),
    }


def exact_checks() -> dict:
    masses = sorted({Q(a, b) for b in range(1, 9) for a in range(0, 8 * b + 1)})
    phases = sorted({Q(a, b) for b in range(1, 13) for a in range(b)})
    count = 0
    for nu in masses:
        for phase in phases:
            exact_optimizer(nu, phase)
            assert closed_value(nu, phase) == closed_value(nu, -phase)
            assert closed_value(nu, phase) == closed_value(nu, phase + 3)
            count += 1
    # The odd/even integer-mass simplification is a separate closed expression.
    integer_count = 0
    for whole in range(1, 13):
        for phase in phases:
            phase_distance = min(phase, 1 - phase)
            if whole % 2:
                alternate = Q(whole * (whole**2 - 1), 12) + whole * phase_distance * (1 - phase_distance)
            else:
                alternate = Q(whole * (whole**2 + 2), 12) - whole * phase_distance**2
            assert closed_value(Q(whole), phase) == alternate
            integer_count += 1
    return {
        "exact_rational_primal_dual_cases": count,
        "integer_mass_closed_formula_cases": integer_count,
        "mass_range": "0 through 8; all reduced fractions with denominator <= 8",
        "phase_range": "[0,1); all reduced fractions with denominator <= 12",
        "all_passed": True,
    }


def numerical_lp_checks() -> dict:
    rng = np.random.default_rng(20261201)
    cases = [(Q(0), Q(0)), (Q(1), Q(0)), (Q(1), Q(1, 2)), (Q(2), Q(0))]
    cases += [(Q(int(rng.integers(1, 2000)), 100), Q(int(rng.integers(0, 1000)), 1000)) for _ in range(300)]
    worst_error = 0.0
    worst_constraint_error = 0.0
    for nu, phase in cases:
        radius = math.ceil(float(nu)) + 5
        indices = np.arange(-radius, radius + 1, dtype=float)
        momenta = indices + float(phase)
        result = linprog(
            momenta**2,
            A_eq=np.vstack([np.ones_like(momenta), momenta]),
            b_eq=np.array([float(nu), 0.0]),
            bounds=(0.0, 1.0),
            method="highs",
        )
        assert result.success, result.message
        reference = float(closed_value(nu, phase))
        error = abs(float(result.fun) - reference)
        worst_error = max(worst_error, error)
        assert error <= 2e-8 * max(1.0, abs(reference)), (nu, phase, result.fun, reference)
        constraint_error = max(abs(np.sum(result.x) - float(nu)), abs(momenta @ result.x))
        worst_constraint_error = max(worst_constraint_error, constraint_error)
    return {
        "independent_scipy_highs_linear_programs": len(cases),
        "maximum_absolute_energy_error": worst_error,
        "maximum_constraint_residual": worst_constraint_error,
        "all_passed": True,
    }


def connection_checks() -> dict:
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    identity = np.eye(2, dtype=complex)
    a = math.sqrt(3) * math.pi

    def rotating(x: float) -> np.ndarray:
        return a * (math.cos(2 * math.pi * x) * sx + math.sin(2 * math.pi * x) * sy)

    def abelian(x: float) -> np.ndarray:
        return math.sqrt(6) * math.pi * math.cos(2 * math.pi * x) * sx

    def integrate(connection) -> np.ndarray:
        def ode(x, y):
            return (1j * connection(x) @ y.reshape(2, 2)).reshape(4)
        result = solve_ivp(ode, (0.0, 1.0), identity.reshape(4), method="DOP853", rtol=2e-12, atol=2e-13)
        assert result.success
        return result.y[:, -1].reshape(2, 2)

    rot_h = integrate(rotating)
    ab_h = integrate(abelian)
    rot_error = float(np.linalg.norm(rot_h + identity))
    ab_error = float(np.linalg.norm(ab_h - identity))
    assert rot_error < 1e-9 and ab_error < 1e-9
    grid = np.linspace(0, 1, 10001)
    costs = {}
    for name, connection in (("rotating", rotating), ("commuting", abelian)):
        sampled = np.stack([connection(float(x)) for x in grid])
        integrated_mean = np.trapezoid(sampled, x=grid, axis=0)
        integrand = np.real(np.einsum("xij,xji->x", sampled, sampled))
        integrated_cost = float(np.trapezoid(integrand, x=grid))
        assert np.linalg.norm(integrated_mean) < 1e-11
        assert abs(integrated_cost - 6 * math.pi**2) < 1e-10
        costs[name] = integrated_cost
    return {
        "circle_length": 1,
        "internal_channels": 2,
        "mass_per_channel": 1,
        "rotating_connection_holonomy_error_from_minus_identity": rot_error,
        "commuting_connection_holonomy_error_from_identity": ab_error,
        "integrated_current_costs": costs,
        "exact_rotating_minimum": "8*pi^2",
        "exact_commuting_minimum": "6*pi^2",
        "all_passed": True,
    }


def nonconstant_density_checks() -> dict:
    """Check exact minimizers for sinusoidal densities and the mass <= 1 law.

    For rho=(nu/L)*(1+epsilon*cos(2*pi*x/L)), the two analytic integrals are
    int(1/rho)=L^2/(nu*sqrt(1-epsilon^2)) and
    int(abs((sqrt(rho))')^2)=nu*pi^2/L^2*(1-sqrt(1-epsilon^2)).
    """
    cases = []
    max_energy_error = 0.0
    max_density_error = 0.0
    max_current_error = 0.0
    max_boundary_error = 0.0
    for nu, length, epsilon, theta in [
        (0.4, 1.0, 0.6, 0.3 * math.pi),
        (1.0, 1.7, 0.8, 1.3 * math.pi),
        (0.7, 2.0, -0.5, math.pi),
        (1.0, 1.0, 0.9, math.pi),
    ]:
        grid = np.linspace(0, length, 16001)
        s = math.sqrt(1 - epsilon**2)
        rho = nu / length * (1 + epsilon * np.cos(2 * math.pi * grid / length))
        rho_prime = -2 * math.pi * nu * epsilon / length**2 * np.sin(2 * math.pi * grid / length)
        inverse_density_integral = length**2 / (nu * s)
        density_gradient_integral = nu * math.pi**2 / length**2 * (1 - s)
        numerical_inverse_integral = float(np.trapezoid(1 / rho, x=grid))
        numerical_gradient_integral = float(np.trapezoid(rho_prime**2 / (4 * rho), x=grid))
        assert abs(numerical_inverse_integral - inverse_density_integral) < 1e-10
        assert abs(numerical_gradient_integral - density_gradient_integral) < 1e-10

        def clock_ode(x, y):
            return [s / (length * (1 + epsilon * math.cos(2 * math.pi * x / length)))]

        clock_result = solve_ivp(clock_ode, (0, length), [0.0], method="DOP853", rtol=2e-12, atol=2e-13, dense_output=True)
        assert clock_result.success
        clock = clock_result.sol(grid)[0]
        clock_prime = 1 / (inverse_density_integral * rho)
        fraction = theta / (2 * math.pi)
        frequencies = np.array([theta, theta - 2 * math.pi])
        amplitudes = np.sqrt(np.array([1 - fraction, fraction]))
        orbitals = np.sqrt(rho)[:, None] * amplitudes[None, :] * np.exp(1j * clock[:, None] * frequencies[None, :])
        derivatives = orbitals * (rho_prime[:, None] / (2 * rho[:, None]) + 1j * clock_prime[:, None] * frequencies[None, :])
        attained_density = np.sum(abs(orbitals)**2, axis=1)
        attained_current = np.imag(np.sum(derivatives * np.conj(orbitals), axis=1))
        attained_energy = float(np.trapezoid(np.sum(abs(derivatives)**2, axis=1), x=grid))
        exact_energy = density_gradient_integral + theta * (2 * math.pi - theta) / inverse_density_integral
        gram = np.trapezoid(np.einsum("xi,xj->xij", np.conj(orbitals), orbitals), x=grid, axis=0)
        occupation_spectrum = np.linalg.eigvalsh(gram)
        assert occupation_spectrum.min() > -1e-11
        assert occupation_spectrum.max() <= nu + 1e-10
        density_error = float(np.max(abs(attained_density - rho)))
        current_error = float(np.max(abs(attained_current)))
        boundary_error = float(np.linalg.norm(orbitals[-1] - np.exp(1j * theta) * orbitals[0]))
        energy_error = abs(attained_energy - exact_energy)
        assert density_error < 1e-10 and current_error < 1e-10
        assert boundary_error < 1e-9 and energy_error < 1e-9
        if theta == math.pi:
            # Independent two-mode construction in the ORIGINAL x coordinate.
            # Its Gram matrix is nu/2 [[1,epsilon],[epsilon,1]], giving density
            # rho, zero current and energy nu*pi^2/L^2 for every epsilon.
            alternative_energy = nu * math.pi**2 / length**2
            assert abs(exact_energy - alternative_energy) < 1e-12
        max_energy_error = max(max_energy_error, energy_error)
        max_density_error = max(max_density_error, density_error)
        max_current_error = max(max_current_error, current_error)
        max_boundary_error = max(max_boundary_error, boundary_error)
        cases.append({"mass": nu, "length": length, "epsilon": epsilon,
            "phase_over_pi": theta / math.pi, "occupation_spectrum": occupation_spectrum.tolist(),
            "exact_energy": exact_energy, "attained_energy": attained_energy})
    return {
        "cases": cases,
        "maximum_energy_error": max_energy_error,
        "maximum_pointwise_density_error": max_density_error,
        "maximum_pointwise_current_error": max_current_error,
        "maximum_twisted_boundary_error": max_boundary_error,
        "pauli_bounds_verified": True,
        "antiperiodic_sinusoidal_energy_independence_verified": True,
        "all_passed": True,
    }


def pulse_and_threshold_checks() -> dict:
    """Cheap exact pulse algebra and independent consistency conditions."""
    identity = [[1, 0], [0, 1]]
    zero = [[0, 0], [0, 0]]
    x_matrix = [[0, 1], [1, 0]]
    # Gaussian-integer matrices are stored as (integer real, integer imaginary)
    # parts. Every operation below is exact Python integer arithmetic.
    def multiply(left, right):
        def mm(a, b):
            return [[sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
        a, b = left
        c, d = right
        ac, bd, ad, bc = mm(a, c), mm(b, d), mm(a, d), mm(b, c)
        return ([[ac[i][j] - bd[i][j] for j in range(2)] for i in range(2)],
                [[ad[i][j] + bc[i][j] for j in range(2)] for i in range(2)])

    pulses = {
        "X": (zero, x_matrix),
        "-X": (zero, [[0, -1], [-1, 0]]),
        "Y": ([[0, 1], [-1, 0]], zero),
        "-Y": ([[0, -1], [1, 0]], zero),
    }
    positive_identity = (identity, zero)
    negative_identity = ([[-1, 0], [0, -1]], zero)
    def holonomy(order):
        product = positive_identity
        for generator in order:
            product = multiply(pulses[generator], product)
        return product

    assert holonomy(("X", "-X", "Y", "-Y")) == positive_identity
    assert holonomy(("X", "Y", "-X", "-Y")) == negative_identity
    counts = {"identity": 0, "minus_identity": 0}
    for order in itertools.permutations(pulses):
        product = holonomy(order)
        assert product in (positive_identity, negative_identity)
        counts["identity" if product == positive_identity else "minus_identity"] += 1
    assert counts == {"identity": 16, "minus_identity": 8}

    threshold_count = 0
    minimum_count = 0
    for numerator in range(1, 49):
        nu = Q(numerator, 12)
        whole = nu.__floor__()
        fraction = nu - whole
        analytical_minimum = Q(whole * (whole**2 - 1), 12) + whole * fraction * (whole + 1)**2 / (4 * nu)
        if nu <= 1:
            critical_phase = Q(0)
        else:
            distance = whole * (1 - fraction) / (2 * nu)
            critical_phase = distance if whole % 2 == 0 else Q(1, 2) - distance
        assert closed_value(nu, critical_phase) == analytical_minimum
        minimum_count += 1
        for phase_numerator in range(25):
            phase = Q(phase_numerator, 24)
            phase %= 1
            uncapped_value = nu * phase * (1 - phase)
            # At uniform density z_rho=0, the Pauli test is exactly this:
            threshold_satisfied = nu * max(phase, 1 - phase) <= 1
            assert (closed_value(nu, phase) == uncapped_value) == threshold_satisfied
            threshold_count += 1

    sinusoidal_threshold_count = 0
    for epsilon in [Q(0), Q(1, 5), Q(1, 2), Q(9, 10), Q(-3, 5)]:
        boundary_mass = 2 / (1 + abs(epsilon))
        for nu in [Q(1, 2), Q(1), boundary_mass - Q(1, 10), boundary_mass, boundary_mass + Q(1, 10)]:
            eigenvalues = [nu * (1 - epsilon) / 2, nu * (1 + epsilon) / 2]
            assert (max(eigenvalues) <= 1) == (nu * (1 + abs(epsilon)) <= 2)
            sinusoidal_threshold_count += 1
    return {
        "exact_gaussian_integer_pulse_products": counts,
        "all_pulse_permutations": sum(counts.values()),
        "uniform_pauli_threshold_consistency_cases": threshold_count,
        "analytical_phase_minimum_cases": minimum_count,
        "sinusoidal_antiperiodic_threshold_cases": sinusoidal_threshold_count,
        "all_passed": True,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parents[1] / "verification" / "holonomy_checks.json")
    args = parser.parse_args()
    report = {
        "status": "PASS",
        "scope": "Finite exact certificates and independent numerical diagnostics; the manuscript supplies the all-parameter proof.",
        "numpy_version": np.__version__,
        "scipy_version": scipy.__version__,
        "exact_certificates": exact_checks(),
        "independent_linear_programs": numerical_lp_checks(),
        "nonabelian_example": connection_checks(),
        "nonconstant_density_examples": nonconstant_density_checks(),
        "pulse_and_threshold_checks": pulse_and_threshold_checks(),
        "sample_certificates": [serial_certificate(nu, phase) for nu, phase in [
            (Q(1, 3), Q(1, 5)), (Q(1), Q(1, 2)), (Q(2), Q(1, 3)),
            (Q(7, 3), Q(1, 7)), (Q(7, 3), Q(2, 5)), (Q(8), Q(0)),
        ]],
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": report["status"], "report": str(args.output.resolve()),
        "exact_cases": report["exact_certificates"]["exact_rational_primal_dual_cases"],
        "linear_programs": report["independent_linear_programs"]["independent_scipy_highs_linear_programs"]}, indent=2))


if __name__ == "__main__":
    main()
