#!/usr/bin/env python3
"""Finite-support quantum checks of the multiport entropy envelope.

This script is numerical supporting evidence, not a proof of EPNI or of
the manuscript's theorems.  All input states have finite photon support.
The simulation uses the direct sum of COMPLETE total-photon sectors up
to the largest photon number present in the input.  Passive evolution
preserves each sector, so there is no discarded photon probability and
no rectangular per-mode cutoff artifact.

Convention: Gamma(U) acts as U on the one-photon sector and maps a product
of coherent states of amplitudes alpha to amplitudes U @ alpha.  The
annihilation operators therefore satisfy Gamma(U)^* a Gamma(U) = U a.
For k modes per port, the single-particle matrix is kron(U, I_k), with
port-major ordering.  Partial traces group occupation strings by their
exact environment occupations.

Dependencies: numpy, scipy.  Run:
  python code/verify_quantum_examples.py --output results/quantum_checks.json
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.linalg import expm, logm
from scipy.optimize import brentq


TOL = 2e-10


def fock_basis(modes: int, total_cutoff: int) -> list[tuple[int, ...]]:
    return sorted(
        (x for x in itertools.product(range(total_cutoff + 1), repeat=modes)
         if sum(x) <= total_cutoff),
        key=lambda x: (sum(x), x),
    )


def thermal_entropy(x: float) -> float:
    if x <= 0:
        return 0.0
    return (x + 1.0) * math.log1p(x) - x * math.log(x)


def entropy_occupation(s: float) -> float:
    if s <= 1e-14:
        return 0.0
    upper = 1.0
    while thermal_entropy(upper) < s:
        upper *= 2.0
    return float(brentq(lambda x: thermal_entropy(x) - s, 0.0, upper,
                        xtol=2e-14, rtol=4 * np.finfo(float).eps))


def entropy(rho: np.ndarray) -> float:
    hermitian = (rho + rho.conj().T) / 2
    eig = np.linalg.eigvalsh(hermitian)
    if eig.min() < -TOL:
        raise AssertionError(f"Non-positive density matrix: {eig.min()}")
    if abs(float(eig.sum()) - 1.0) > TOL:
        raise AssertionError(f"Density matrix trace: {eig.sum()}")
    eig = eig[eig > 1e-14]
    return float(-np.dot(eig, np.log(eig)))


def pure_state(basis: list[tuple[int, ...]],
               amplitudes: dict[tuple[int, ...], complex]) -> np.ndarray:
    index = {x: i for i, x in enumerate(basis)}
    vec = np.zeros(len(basis), dtype=complex)
    for occupation, value in amplitudes.items():
        vec[index[occupation]] = value
    vec /= np.linalg.norm(vec)
    return np.outer(vec, vec.conj())


def mixture(*terms: tuple[float, np.ndarray]) -> np.ndarray:
    assert abs(sum(p for p, _ in terms) - 1) < 1e-12
    return sum(p * rho for p, rho in terms)


def fourier(m: int) -> np.ndarray:
    indices = np.arange(m)
    return np.exp(2j * np.pi * np.outer(indices, indices) / m) / math.sqrt(m)


def seeded_unitary(m: int, seed: int) -> np.ndarray:
    rng = np.random.default_rng(seed)
    z = rng.normal(size=(m, m)) + 1j * rng.normal(size=(m, m))
    q, r = np.linalg.qr(z)
    diagonal = np.diag(r)
    return q * (diagonal / np.abs(diagonal))


def second_quantization(single_particle: np.ndarray,
                        basis: list[tuple[int, ...]]) -> tuple[np.ndarray, dict]:
    d = single_particle.shape[0]
    assert single_particle.shape == (d, d)
    assert np.linalg.norm(single_particle.conj().T @ single_particle - np.eye(d)) < TOL
    raw_generator = logm(single_particle)
    generator = (raw_generator - raw_generator.conj().T) / 2
    single_particle_error = np.linalg.norm(expm(generator) - single_particle)
    assert single_particle_error < TOL
    indices = {x: i for i, x in enumerate(basis)}
    lifted = np.zeros((len(basis), len(basis)), dtype=complex)
    for column, occupation in enumerate(basis):
        for j in range(d):
            if occupation[j] == 0:
                continue
            after_annihilation = list(occupation)
            after_annihilation[j] -= 1
            for i in range(d):
                after_creation = after_annihilation.copy()
                after_creation[i] += 1
                amplitude = math.sqrt(occupation[j] * (after_annihilation[i] + 1))
                row = indices[tuple(after_creation)]
                lifted[row, column] += generator[i, j] * amplitude
    assert np.linalg.norm(lifted + lifted.conj().T) < TOL
    passive = expm(lifted)
    one_photon = [indices[tuple(int(i == j) for i in range(d))] for j in range(d)]
    one_photon_error = np.linalg.norm(passive[np.ix_(one_photon, one_photon)] - single_particle)
    unitarity_error = np.linalg.norm(passive.conj().T @ passive - np.eye(len(basis)))
    number = np.array([sum(x) for x in basis], dtype=float)
    number_commutator_error = np.linalg.norm(number[:, None] * passive - passive * number[None, :])
    assert max(one_photon_error, unitarity_error, number_commutator_error) < TOL
    return passive, {
        "one_photon_convention_error": float(one_photon_error),
        "unitarity_error": float(unitarity_error),
        "number_commutator_error": float(number_commutator_error),
        "matrix_log_reconstruction_error": float(single_particle_error),
    }


def embed_product(port_bases: list[list[tuple[int, ...]]],
                  port_states: list[np.ndarray],
                  full_basis: list[tuple[int, ...]]) -> np.ndarray:
    full_index = {x: i for i, x in enumerate(full_basis)}
    tuples = list(itertools.product(*(range(len(b)) for b in port_bases)))
    embedded_indices = []
    for local_indices in tuples:
        occupation = tuple(itertools.chain.from_iterable(
            port_bases[j][local_indices[j]] for j in range(len(port_bases))))
        embedded_indices.append(full_index[occupation])
    tensor = port_states[0]
    for state in port_states[1:]:
        tensor = np.kron(tensor, state)
    rho = np.zeros((len(full_basis), len(full_basis)), dtype=complex)
    rho[np.ix_(embedded_indices, embedded_indices)] = tensor
    return rho


def trace_to_port(rho: np.ndarray, full_basis: list[tuple[int, ...]],
                  keep: tuple[int, ...], cutoff: int) -> np.ndarray:
    local_basis = fock_basis(len(keep), cutoff)
    local_index = {x: i for i, x in enumerate(local_basis)}
    excluded = tuple(i for i in range(len(full_basis[0])) if i not in keep)
    groups: dict[tuple[int, ...], list[tuple[int, int]]] = {}
    for global_index, occupation in enumerate(full_basis):
        local = tuple(occupation[i] for i in keep)
        environment = tuple(occupation[i] for i in excluded)
        groups.setdefault(environment, []).append((local_index[local], global_index))
    marginal = np.zeros((len(local_basis), len(local_basis)), dtype=complex)
    for entries in groups.values():
        loc, glob = zip(*entries)
        marginal[np.ix_(loc, loc)] += rho[np.ix_(glob, glob)]
    return marginal


def two_mode_negativity(rho: np.ndarray, basis: list[tuple[int, ...]]) -> float:
    assert len(basis[0]) == 2
    local_dimension = max(max(x) for x in basis) + 1
    rectangular = np.zeros((local_dimension**2, local_dimension**2), dtype=complex)
    ids = [x[0] * local_dimension + x[1] for x in basis]
    rectangular[np.ix_(ids, ids)] = rho
    partial_transpose = rectangular.reshape((local_dimension,) * 4).transpose(0, 3, 2, 1)
    eig = np.linalg.eigvalsh(partial_transpose.reshape(rectangular.shape))
    return float(-eig[eig < 0].sum())


def run_case(name: str, description: str, port_unitary: np.ndarray,
             port_bases: list[list[tuple[int, ...]]], port_states: list[np.ndarray],
             expected_total_correlation: float | None = None) -> dict:
    m = len(port_states)
    k = len(port_bases[0][0])
    cutoff = sum(max(map(sum, basis)) for basis in port_bases)
    basis = fock_basis(m * k, cutoff)
    single_particle = np.kron(port_unitary, np.eye(k))
    passive, diagnostics = second_quantization(single_particle, basis)
    rho_in = embed_product(port_bases, port_states, basis)
    rho_out = passive @ rho_in @ passive.conj().T
    source_entropies = np.array([entropy(rho) for rho in port_states])
    occupation = np.array([entropy_occupation(s / k) for s in source_entropies])
    B = np.abs(port_unitary)**2
    target = k * np.array([thermal_entropy(x) for x in B @ occupation])
    observed = np.array([entropy(trace_to_port(rho_out, basis,
                                              tuple(range(i * k, (i + 1) * k)), cutoff))
                         for i in range(m)])
    source_joint_entropy = entropy(rho_in)
    output_joint_entropy = entropy(rho_out)
    total_correlation = float(observed.sum() - output_joint_entropy)
    bound = float(target.sum() - source_entropies.sum())
    entropy_error = abs(output_joint_entropy - source_entropies.sum())
    product_entropy_error = abs(source_joint_entropy - source_entropies.sum())
    number = np.array([sum(x) for x in basis])
    input_energy = float(np.dot(number, np.diag(rho_in).real))
    output_energy = float(np.dot(number, np.diag(rho_out).real))
    assert np.min(observed - target) >= -TOL
    assert total_correlation >= bound - TOL
    assert entropy_error < TOL
    assert product_entropy_error < TOL
    assert abs(input_energy - output_energy) < TOL
    if expected_total_correlation is not None:
        assert abs(total_correlation - expected_total_correlation) < TOL
    negativities = ([two_mode_negativity(rho, b) for rho, b in zip(port_states, port_bases)]
                    if k == 2 else None)
    if k == 2:
        assert all(value > 1e-3 for value in negativities)
    return {
        "name": name,
        "description": description,
        "ports": m,
        "modes_per_port": k,
        "total_photon_cutoff": cutoff,
        "invariant_subspace_dimension": len(basis),
        "discarded_photon_probability": 0,
        "stochastic_matrix": B.tolist(),
        "source_entropies_nats": source_entropies.tolist(),
        "source_entropy_occupations": occupation.tolist(),
        "marginal_entropies_nats": observed.tolist(),
        "marginal_lower_bounds_nats": target.tolist(),
        "marginal_slacks_nats": (observed - target).tolist(),
        "output_total_correlation_nats": total_correlation,
        "total_correlation_lower_bound_nats": bound,
        "joint_entropy_error": float(entropy_error),
        "input_product_entropy_error": float(product_entropy_error),
        "input_total_mean_photons": input_energy,
        "output_total_mean_photons": output_energy,
        "internal_entanglement_negativities": negativities,
        "expected_total_correlation_nats": expected_total_correlation,
        **diagnostics,
        "passed": True,
    }


def examples() -> list[dict]:
    one = fock_basis(1, 1)
    two = fock_basis(1, 2)
    vacuum = pure_state(one, {(0,): 1})
    one_photon = pure_state(one, {(1,): 1})
    mixed_one = mixture((0.35, vacuum), (0.65, one_photon))
    coherent_superposition = pure_state(two, {(0,): 1, (2,): 1j})
    cases = [run_case(
        "hong_ou_mandel_benchmark",
        "One photon in each of two ports; exact two-photon interference benchmark.",
        fourier(2), [one, one], [one_photon, one_photon], 2 * math.log(2)),
        run_case(
        "two_ports_nongaussian_balanced",
        "A mixed vacuum/one-photon source and a pure vacuum/two-photon superposition.",
        fourier(2), [one, two], [mixed_one, coherent_superposition]),
        run_case(
        "two_ports_nongaussian_nonuniform",
        "Same unequal-entropy sources with one fixed seeded nonuniform unitary.",
        seeded_unitary(2, 20261201), [one, two], [mixed_one, coherent_superposition]),
    ]
    third = mixture((0.4, pure_state(two, {(0,): 1})),
                    (0.6, pure_state(two, {(2,): 1})))
    superposition_one = pure_state(one, {(0,): 1, (1,): 1})
    for name, u in [("balanced", fourier(3)), ("nonuniform", seeded_unitary(3, 273))]:
        cases.append(run_case(
            f"three_ports_nongaussian_{name}",
            "Three independent non-Gaussian inputs, including a coherent finite Fock superposition.",
            u, [one, one, two], [mixed_one, superposition_one, third]))
    internal_one = fock_basis(2, 1)
    internal_two = fock_basis(2, 2)
    bell_one = pure_state(internal_one, {(1, 0): 1, (0, 1): 1})
    bell_two = pure_state(internal_two, {(0, 0): 1, (1, 1): 1})
    entangled_first = mixture((0.65, bell_one),
                              (0.35, pure_state(internal_one, {(0, 0): 1})))
    entangled_second = mixture((0.55, bell_two),
                               (0.45, pure_state(internal_two, {(1, 0): 1})))
    for name, u in [("balanced", fourier(2)), ("nonuniform", seeded_unitary(2, 31415))]:
        cases.append(run_case(
            f"internally_entangled_two_mode_ports_{name}",
            "Each two-mode input port is internally entangled; the two ports are independent.",
            u, [internal_one, internal_two], [entangled_first, entangled_second]))
    return cases


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("results/quantum_checks.json"))
    args = parser.parse_args()
    cases = examples()
    report = {
        "purpose": "Supporting numerical checks, not a formal or analytic proof",
        "method": "Exact invariant total-photon sectors; floating-point matrix functions",
        "entropy_units": "nats",
        "tolerance": TOL,
        "all_passed": all(case["passed"] for case in cases),
        "case_count": len(cases),
        "cases": cases,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"all_passed": report["all_passed"], "case_count": len(cases),
                      "maximum_invariant_subspace_dimension": max(c["invariant_subspace_dimension"] for c in cases),
                      "smallest_marginal_slack_nats": min(min(c["marginal_slacks_nats"]) for c in cases),
                      "output": str(args.output)}, indent=2))


if __name__ == "__main__":
    main()
