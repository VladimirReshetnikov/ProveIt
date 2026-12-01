#!/usr/bin/env python3
"""Numerical checks of extensive imaginary-time product estimates.

These checks are sanity checks, not a substitute for the proof. Hamiltonians
include Pauli Y and therefore have genuinely complex off-diagonal entries.
Only small instances are diagonalized. Requires numpy and scipy.
"""
from __future__ import annotations
import argparse
import json
from pathlib import Path
import numpy as np
from scipy.linalg import expm
from scipy.special import logsumexp

I = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.diag([1, -1]).astype(complex)


def embed_product(n, assignments):
    ans = np.ones((1, 1), dtype=complex)
    for site in range(n):
        ans = np.kron(ans, assignments.get(site, I))
    return ans


def make_terms(n, seed=51073):
    rng = np.random.default_rng(seed + n)
    terms = []
    for site in range(n):
        coeff = rng.normal(size=3)
        coeff /= np.linalg.norm(coeff)
        op = sum(c * p for c, p in zip(coeff, (X, Y, Z)))
        terms.append(({site}, 0.7 * embed_product(n, {site: op})))
    edges = {(min(i, (i + 1) % n), max(i, (i + 1) % n)) for i in range(n)}
    for u, v in sorted(edges):
        op = (0.39 * embed_product(n, {u: X, v: X})
              + 0.43 * embed_product(n, {u: Y, v: Z})
              - 0.31 * embed_product(n, {u: Z, v: Y}))
        op /= max(1.0, np.linalg.norm(op, 2))
        terms.append(({u, v}, op))
    return terms


def layer_terms(terms):
    layers = []
    support = []
    for sites, op in terms:
        for idx, used in enumerate(support):
            if sites.isdisjoint(used):
                support[idx] |= sites
                layers[idx].append(op)
                break
        else:
            support.append(set(sites))
            layers.append([op])
    return layers


def sym_product(layers, t, bits=None):
    size = layers[0][0].shape[0]
    q = np.eye(size, dtype=complex)
    min_gate_eigenvalue = 1.0
    for layer in layers:
        for op in layer:
            gate = expm(-t * op / 2)
            if bits is not None:
                scale = 2 ** bits
                gate = (np.rint(gate.real * scale)
                        + 1j * np.rint(gate.imag * scale)) / scale
                gate = (gate + gate.conj().T) / 2
            min_gate_eigenvalue = min(min_gate_eigenvalue,
                                     float(np.linalg.eigvalsh(gate)[0]))
            q = q @ gate
    p = q @ q.conj().T
    p = (p + p.conj().T) / 2
    return q, p, min_gate_eigenvalue


def positive_log(p):
    values, vectors = np.linalg.eigh(p)
    if values[0] <= 0:
        raise ValueError("Numerically non-positive matrix")
    return (vectors * np.log(values)) @ vectors.conj().T


def run():
    records, gibbs_records, rounding_records = [], [], []
    for n in range(2, 7):
        terms = make_terms(n)
        layers = layer_terms(terms)
        h = sum(op for _, op in terms)
        eig_h = np.linalg.eigvalsh(h)
        for t in [0.08, 0.04, 0.02, 0.01, 0.005]:
            q, p, min_gate = sym_product(layers, t)
            h_eff = -positive_log(p) / t
            energy_error = float(np.linalg.norm(h_eff - h, 2))
            e = expm(t * h / 2) @ q
            rel = e @ e.conj().T
            rel = (rel + rel.conj().T) / 2
            relative_log_error = float(np.max(np.abs(np.log(np.linalg.eigvalsh(rel)))))
            records.append(dict(n=n, terms=len(terms), layers=len(layers), t=t,
                                effective_energy_error=energy_error,
                                energy_error_over_n_t2=energy_error / (n*t*t),
                                sandwich_log_error=relative_log_error,
                                sandwich_error_over_n_t3=relative_log_error / (n*t**3)))

        beta, r = 3.0, 96
        t = beta / r
        _, p, _ = sym_product(layers, t)
        eig_p, vec_p = np.linalg.eigh(p)
        log_weights = r * np.log(eig_p)
        log_zp = float(logsumexp(log_weights))
        weights = np.exp(log_weights - log_zp)
        sigma = (vec_p * weights) @ vec_p.conj().T
        measured_energy = float(np.trace(sigma @ h).real)
        h_eff = -positive_log(p) / t
        delta = float(np.linalg.norm(h_eff-h, 2))
        bound = float(eig_h[0] + 2*delta + n*np.log(2)/beta)
        free_h = -float(logsumexp(-beta*eig_h))/beta
        free_eff = -log_zp/beta
        assert measured_energy <= bound + 1e-9
        assert abs(free_eff-free_h) <= delta + 1e-9
        gibbs_records.append(dict(n=n, beta=beta, r=r,
                                  exact_ground_energy=float(eig_h[0]),
                                  approximate_state_energy=measured_energy,
                                  certified_variational_upper_bound=bound,
                                  observed_effective_hamiltonian_error=delta,
                                  observed_free_energy_error=abs(free_eff-free_h)))

        q, p, _ = sym_product(layers, 0.03)
        for bits in [14, 18, 22]:
            qr, pr, minimum = sym_product(layers, 0.03, bits=bits)
            assert minimum > 0
            log_error = float(np.linalg.norm(positive_log(pr)-positive_log(p), 2))
            rounding_records.append(dict(n=n, bits=bits,
                                         min_rounded_gate_eigenvalue=minimum,
                                         product_log_error=log_error,
                                         product_log_error_over_n_roundoff=log_error/(n*2**(-bits))))
    return dict(description=__doc__, trotter=records, gibbs=gibbs_records,
                rational_rounding=rounding_records,
                summary=dict(max_energy_error_over_n_t2=max(x['energy_error_over_n_t2'] for x in records),
                             max_sandwich_error_over_n_t3=max(x['sandwich_error_over_n_t3'] for x in records),
                             all_variational_and_free_energy_checks_passed=True,
                             all_rounded_gates_positive=True))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', default='trotter_validation.json')
    args = parser.parse_args()
    result = run()
    Path(args.output).write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result['summary'], indent=2))
