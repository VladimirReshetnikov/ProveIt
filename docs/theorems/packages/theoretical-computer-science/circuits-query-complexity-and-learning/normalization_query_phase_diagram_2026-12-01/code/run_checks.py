"""Substantive algebra, oracle-accounting, and illustrative moment checks.

Exact finite-state identities use fractions.Fraction and exhaustive joint
enumeration. Gaussian formulas are checked independently. Optional NumPy
and SciPy enable numerical examples; they are not needed for the exact
checks or the reference reduction.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import random
from fractions import Fraction
from pathlib import Path

from product_annealing import (
    CountingOracle,
    ProductOracle,
    curvature_stage_count,
    direct_gaussian_importance,
    estimate_log_normalizer,
    repetitions_for_confidence,
    stage_count,
)


def exact_finite_state_checks() -> dict:
    rng = random.Random(20261201)
    cases = 0
    joint_points = 0
    for number_of_states in (2, 3):
        for stages in range(1, 6):
            for trial in range(12):
                weights = [Fraction(rng.randint(1, 7), rng.randint(1, 5))
                           for _ in range(number_of_states)]
                factors = []
                for _ in range(number_of_states):
                    denominator = rng.randint(1, 7)
                    factors.append(Fraction(rng.randint(1, denominator), denominator))
                if trial == 0:
                    factors = [Fraction(1)] * number_of_states
                z = [sum(w * a**power for w, a in zip(weights, factors))
                     for power in range(stages + 2)]
                mass = Fraction(0)
                mean = Fraction(0)
                second = Fraction(0)
                for state_tuple in itertools.product(range(number_of_states), repeat=stages):
                    probability = Fraction(1)
                    estimator = z[0]
                    for i, state in enumerate(state_tuple):
                        probability *= weights[state] * factors[state]**i / z[i]
                        estimator *= factors[state]
                    mass += probability
                    mean += probability * estimator
                    second += probability * estimator**2
                    joint_points += 1
                assert mass == 1
                assert mean == z[stages]
                relative_second = second / mean**2
                telescoped = z[0] * z[stages + 1] / (z[1] * z[stages])
                assert relative_second == telescoped
                assert 1 <= relative_second <= z[0] / z[1]
                assert all(z[i + 1] <= z[i] for i in range(stages + 1))
                cases += 1
    return {
        "status": "passed",
        "arithmetic": "exact fractions.Fraction",
        "cases": cases,
        "exhaustively_enumerated_joint_states": joint_points,
        "identities": [
            "total joint probability is exactly one",
            "E[Y] = Z_m",
            "E[Y^2]/E[Y]^2 = Z_0*Z_(m+1)/(Z_1*Z_m)",
            "1 <= relative second moment <= Z_0/Z_1",
        ],
    }


def rational_quadratic(point):
    x, y = point
    return (
        Fraction(3, 4) * (x*x + y*y) + Fraction(1, 4) * x*y,
        (Fraction(3, 2)*x + Fraction(1, 4)*y,
         Fraction(1, 4)*x + Fraction(3, 2)*y),
    )


def oracle_and_hessian_checks() -> dict:
    # The original Hessian has exact eigenvalues 5/4 and 7/4.
    # Each lifted block has eigenvalues 1+t/4 and 1+3t/4.
    rng = random.Random(31201)
    cases = 0
    for stages in range(1, 8):
        for _ in range(5):
            original = CountingOracle(rational_quadratic, 2)
            lifted = ProductOracle(original, stages)
            point = [Fraction(rng.randint(-5, 5), rng.randint(1, 5))
                     for _ in range(2 * stages)]
            value, gradient = lifted(point)
            expected_value = Fraction(0)
            expected_gradient = []
            for i in range(stages):
                x, y = point[2*i:2*i+2]
                t = Fraction(i, stages)
                diagonal = 1 + t/2
                offdiagonal = t/4
                expected_value += diagonal*(x*x+y*y)/2 + offdiagonal*x*y
                expected_gradient.extend((diagonal*x+offdiagonal*y,
                                          offdiagonal*x+diagonal*y))
                assert 1 <= 1+t/4 <= 2
                assert 1 <= 1+3*t/4 <= 2
            assert value == expected_value
            assert tuple(expected_gradient) == gradient
            assert original.queries == stages - 1
            assert lifted.queries == 1
            cases += 1

    # A deliberately non-sampling callback exercises only cost accounting.
    # It has NO TV guarantee and its numerical output is not an estimate.
    accounting_cases = []
    for calls, delta in ((0, None), (3, None), (2, 0.2)):
        def cost_only_callback(*, oracle, dimension, rng):
            point = (Fraction(0),) * dimension
            for _ in range(calls):
                value, gradient = oracle(point)
                assert value == 0 and all(g == 0 for g in gradient)
            return point

        result = estimate_log_normalizer(
            rational_quadratic, 2, Fraction(1, 2), cost_only_callback,
            delta=delta, rng=random.Random(9), sampler_query_cap=calls,
        )
        runs = 1 if delta is None else repetitions_for_confidence(delta)
        expected = runs * ((result.stages-1)*calls + result.stages)
        assert result.original_queries == expected == result.exact_query_accounting
        accounting_cases.append({
            "stages": result.stages,
            "runs": runs,
            "lifted_calls_per_run": calls,
            "charged_original_calls": result.original_queries,
            "expected_original_calls": expected,
        })
    return {
        "status": "passed",
        "rational_value_gradient_and_hessian_cases": cases,
        "base_hessian_eigenvalues": ["5/4", "7/4"],
        "lifted_hessian_eigenvalues": ["1+t/4", "1+3*t/4"],
        "cost_only_callback_has_no_sampling_guarantee": True,
        "accounting_cases": accounting_cases,
    }


def gaussian_log_relative_second(eigenvalues, stages):
    h = 1.0/stages
    # Equivalent to the telescoped partition-function expression, but
    # avoids subtracting nearly equal logarithms for large stages.
    return 0.5*math.fsum(
        math.log1p(h*(lam-1.0)**2 / (lam+h*(lam-1.0)))
        for lam in eigenvalues
    )


def gaussian_moment_checks() -> dict:
    cases = 0
    maximum_identity_error = 0.0
    for d in (2, 3, 8, 32):
        for stages in (1, 2, 5, 16, 128, 256):
            for mode in range(3):
                if mode == 0:
                    eigenvalues = [1.0]*d
                elif mode == 1:
                    eigenvalues = [2.0]*d
                else:
                    eigenvalues = [1.0+(i+1)/(d+1) for i in range(d)]
                h = 1.0/stages
                def log_z(t):
                    return 0.5*d*math.log(2*math.pi) - 0.5*math.fsum(
                        math.log1p(t*(lam-1)) for lam in eigenvalues
                    )
                direct = math.fsum(
                    log_z((i+2)*h) - 2*log_z((i+1)*h) + log_z(i*h)
                    for i in range(stages)
                )
                closed = gaussian_log_relative_second(eigenvalues, stages)
                error = abs(direct-closed)
                maximum_identity_error = max(maximum_identity_error, error)
                assert error < 2e-10
                assert -1e-14 <= closed <= d/(2*stages) + 1e-14
                cases += 1
        for epsilon in (0.5, 0.25, 0.1):
            stages = stage_count(d, epsilon)
            log_moment = gaussian_log_relative_second([2.0]*d, stages)
            assert math.expm1(log_moment) <= epsilon**2/32 + 1e-14
    low_curvature_cases = 0
    for d in (2, 8, 32, 128):
        for beta in (Fraction(1, 100), Fraction(1, 20), Fraction(1, 10)):
            for epsilon in (Fraction(1, 2), Fraction(1, 5), Fraction(1, 20)):
                stages = curvature_stage_count(d, epsilon, beta)
                log_moment = gaussian_log_relative_second([1.0+float(beta)]*d, stages)
                assert log_moment <= float(beta*beta*d)/stages + 1e-14
                assert math.expm1(log_moment) <= float(epsilon*epsilon)/32 + 1e-14
                if beta*beta*d <= 1:
                    b = float(beta)
                    direct_log_moment = 0.5*d*math.log1p(b*b/(1+2*b))
                    assert math.expm1(direct_log_moment) <= 2*float(beta*beta*d)+1e-14
                    assert math.expm1(direct_log_moment)/stages <= float(epsilon*epsilon)/32+1e-14
                low_curvature_cases += 1
    return {
        "status": "passed",
        "cases": cases,
        "maximum_float_identity_error": maximum_identity_error,
        "low_curvature_cases": low_curvature_cases,
        "checks": [
            "stagewise Gaussian second moments equal stable telescoped formula",
            "log relative second moment <= d/(2*m)",
            "the theorem stage count implies relative variance <= epsilon^2/32",
            "curvature schedule satisfies log relative moment <= beta^2*d/m",
            "direct importance relative variance <= 2*beta^2*d in its promised regime",
        ],
    }


def optional_gaussian_demo() -> dict:
    try:
        import numpy as np
    except ImportError:
        return {"status": "skipped", "reason": "NumPy unavailable"}
    eigenvalues = np.array([1.0, 1.25, 1.5, 2.0])
    d = len(eigenvalues)
    epsilon = 0.25
    stages = stage_count(d, epsilon)
    samples = 2000
    rng = np.random.default_rng(20261201)
    t = np.arange(stages)/stages
    curvature = 1+t[:, None]*(eigenvalues-1)[None, :]
    log_z = 0.5*d*math.log(2*math.pi)-0.5*float(np.log(eigenvalues).sum())
    log_z0 = 0.5*d*math.log(2*math.pi)
    relative = []
    for _ in range(20):
        x = rng.normal(size=(samples//20, stages, d))/np.sqrt(curvature)[None, :, :]
        energies = 0.5*((eigenvalues-1)[None, None, :]*x*x).sum(axis=2)
        log_estimates = log_z0-energies.mean(axis=1)
        relative.extend(np.exp(log_estimates-log_z).tolist())
    values = np.asarray(relative)
    return {
        "status": "illustrative numerical experiment completed",
        "dimension": d,
        "epsilon": epsilon,
        "stages": stages,
        "ideal_independent_trials": samples,
        "true_log_normalizer": log_z,
        "empirical_relative_mean": float(values.mean()),
        "empirical_relative_variance": float(values.var(ddof=1)),
        "exact_formula_relative_variance": math.expm1(
            gaussian_log_relative_second(eigenvalues, stages)
        ),
        "empirical_failure_fraction": float(np.mean(np.abs(values-1)>epsilon)),
        "scope": "known diagonal Gaussian family; does not implement the general source sampler",
    }


def log_cosh(x):
    a = abs(float(x))
    return a + math.log1p(math.exp(-2*a)) - math.log(2.0)


def optional_logcosh_demo() -> dict:
    try:
        from scipy.integrate import quad
    except ImportError:
        return {"status": "skipped", "reason": "SciPy unavailable"}
    d, amplitude, epsilon = 2, 0.7, 0.25
    stages = stage_count(d, epsilon)
    h = 1.0/stages

    quadrature = {}
    for t in (0.0, h, 1.0, 1.0+h):
        value, error = quad(
            lambda x: math.exp(-0.5*x*x-t*amplitude*log_cosh(x)),
            -math.inf, math.inf, epsabs=1e-12, epsrel=1e-12,
        )
        quadrature[t] = (value, error)
    log_z = d*math.log(quadrature[1.0][0])
    log_r = d*(math.log(quadrature[0.0][0])+math.log(quadrature[1.0+h][0])
               -math.log(quadrature[h][0])-math.log(quadrature[1.0][0]))
    assert -1e-11 <= log_r <= d/(2*stages)+1e-11

    def original_oracle(point):
        potential = math.fsum(0.5*x*x+amplitude*log_cosh(x) for x in point)
        gradient = tuple(x+amplitude*math.tanh(x) for x in point)
        return potential, gradient

    proposals = 0
    accepted = 0
    def ideal_family_sampler(*, oracle, dimension, rng):
        # For this known separable family, rejection from independent
        # standard Gaussians samples each tempered coordinate. This is
        # an ideal-family illustration, not the imported general sampler.
        nonlocal proposals, accepted
        assert dimension == d*stages
        output = []
        for i in range(stages):
            t = i/stages
            for _ in range(d):
                while True:
                    proposals += 1
                    x = rng.gauss(0.0, 1.0)
                    if rng.random() <= math.exp(-t*amplitude*log_cosh(x)):
                        output.append(x)
                        accepted += 1
                        break
        return output

    rng = random.Random(10012026)
    trials = 500
    ratios = []
    original_calls = 0
    for _ in range(trials):
        result = estimate_log_normalizer(
            original_oracle, d, epsilon, ideal_family_sampler,
            schedule="elementary", rng=rng, sampler_query_cap=0,
        )
        ratios.append(math.exp(result.log_estimate-log_z))
        original_calls += result.original_queries
        assert result.original_queries == stages
    mean = math.fsum(ratios)/trials
    variance = math.fsum((x-mean)**2 for x in ratios)/(trials-1)
    # Analytically Hess V = diag(1+a*sech(x_j)^2), hence [I,(1+a)I].
    return {
        "status": "illustrative numerical experiment completed",
        "potential": "sum_j [x_j^2/2 + 0.7*log(cosh(x_j))]",
        "hessian_formula": "diag(1+0.7*sech(x_j)^2)",
        "analytic_hessian_interval": [1.0, 1.7],
        "known_minimizer": [0.0, 0.0],
        "dimension": d,
        "epsilon": epsilon,
        "stages": stages,
        "ideal_independent_trials": trials,
        "quadrature_true_log_normalizer": log_z,
        "max_reported_one_dimensional_quadrature_error": max(x[1] for x in quadrature.values()),
        "empirical_relative_mean": mean,
        "empirical_relative_variance": variance,
        "quadrature_formula_relative_variance": math.expm1(log_r),
        "empirical_failure_fraction": sum(abs(x-1)>epsilon for x in ratios)/trials,
        "rejection_proposals": proposals,
        "accepted_coordinates": accepted,
        "total_original_oracle_calls": original_calls,
        "sampler_oracle_calls": 0,
        "scope": (
            "special known separable family; floating-point rejection and quadrature. "
            "No finite-precision theorem or general sampler implementation is claimed."
        ),
    }


def optional_low_beta_demo() -> dict:
    try:
        from scipy.integrate import quad
    except ImportError:
        return {"status": "skipped", "reason": "SciPy unavailable"}
    dimension, beta, epsilon = 2, Fraction(1, 5), Fraction(1, 5)
    b = float(beta)
    rng = random.Random(71201)
    trials = 1000
    rows = []
    for family in ("diagonal Gaussian", "logcosh"):
        if family == "diagonal Gaussian":
            def oracle(point):
                return (0.5*(1+b)*math.fsum(x*x for x in point),
                        tuple((1+b)*x for x in point))
            true_log_z = 0.5*dimension*(math.log(2*math.pi)-math.log1p(b))
            log_relative_moment = 0.5*dimension*math.log1p(b*b/(1+2*b))
            quadrature_error = 0.0
        else:
            def oracle(point):
                return (math.fsum(0.5*x*x+b*log_cosh(x) for x in point),
                        tuple(x+b*math.tanh(x) for x in point))
            integrals = []
            errors = []
            for t in (0.0, 1.0, 2.0):
                value, error = quad(
                    lambda x: math.exp(-0.5*x*x-t*b*log_cosh(x)),
                    -math.inf, math.inf, epsabs=1e-12, epsrel=1e-12,
                )
                integrals.append(value)
                errors.append(error)
            true_log_z = dimension*math.log(integrals[1])
            log_relative_moment = dimension*(
                math.log(integrals[0])+math.log(integrals[2])-2*math.log(integrals[1])
            )
            quadrature_error = max(errors)
        ratios = []
        calls = 0
        for _ in range(trials):
            result = direct_gaussian_importance(
                oracle, dimension, epsilon, beta, rng=rng
            )
            ratios.append(math.exp(result.log_estimate-true_log_z))
            calls += result.original_queries
        mean = math.fsum(ratios)/trials
        variance = math.fsum((r-mean)**2 for r in ratios)/(trials-1)
        count = curvature_stage_count(dimension, epsilon, beta)
        assert calls == count*trials
        rows.append({
            "family": family,
            "true_log_normalizer": true_log_z,
            "samples_and_original_queries_per_run": count,
            "total_original_queries": calls,
            "empirical_relative_mean": mean,
            "empirical_relative_variance": variance,
            "moment_formula_relative_variance_of_average": math.expm1(log_relative_moment)/count,
            "empirical_failure_fraction": sum(abs(r-1)>float(epsilon) for r in ratios)/trials,
            "quadrature_error": quadrature_error,
        })
    return {
        "status": "illustrative numerical experiment completed",
        "dimension": dimension,
        "beta": str(beta),
        "epsilon": str(epsilon),
        "beta_squared_times_dimension": str(beta*beta*dimension),
        "independent_trials_per_family": trials,
        "imported_sampler_used": False,
        "examples": rows,
        "scope": "floating-point direct importance sampling; identities and oracle counts checked separately",
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("checks.json"))
    parser.add_argument("--skip-demos", action="store_true")
    args = parser.parse_args()
    report = {
        "title": "Product-space normalization verification",
        "exact_finite_state": exact_finite_state_checks(),
        "oracle_and_hessian": oracle_and_hessian_checks(),
        "gaussian_moments": gaussian_moment_checks(),
        "scope": {
            "proved_by_exhaustive_checks": "the stated finite rational identities only",
            "not_implemented": "the general imported subpolynomial sampler",
            "not_claimed": "a full formalization or a finite-precision complexity guarantee",
        },
    }
    if not args.skip_demos:
        report["gaussian_demo"] = optional_gaussian_demo()
        report["logcosh_demo"] = optional_logcosh_demo()
        report["low_beta_direct_demo"] = optional_low_beta_demo()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")
    print(json.dumps({
        "status": "all deterministic checks passed",
        "output": str(args.output.resolve()),
        "finite_state_cases": report["exact_finite_state"]["cases"],
        "exhaustive_joint_states": report["exact_finite_state"]["exhaustively_enumerated_joint_states"],
        "gaussian_moment_cases": report["gaussian_moments"]["cases"],
    }, indent=2))


if __name__ == "__main__":
    main()
