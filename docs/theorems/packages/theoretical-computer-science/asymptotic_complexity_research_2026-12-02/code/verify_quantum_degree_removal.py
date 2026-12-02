#!/usr/bin/env python3
"""Finite sanity checks for quantum_degree_removal.tex.

These checks do not implement the imported subexponential model counter or
prove the asymptotic theorem. They independently test the finite tomography,
entropy-chain, moment-penalty, and exact error-ledger identities.
"""
from fractions import Fraction
from pathlib import Path
import json
import argparse
import math
import numpy as np

SEED = 20261202
rng = np.random.default_rng(SEED)
PAULIS = [
    np.array([[0, 1], [1, 0]], dtype=complex),
    np.array([[0, -1j], [1j, 0]], dtype=complex),
    np.array([[1, 0], [0, -1]], dtype=complex),
]
ID = np.eye(2, dtype=complex)
POVM = [(ID + sign * p) / 6 for p in PAULIS for sign in [-1, 1]]


def state(d):
    a = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    a = a @ a.conj().T
    return a / np.trace(a).real


def entropy(a):
    eig = np.linalg.eigvalsh((a + a.conj().T) / 2)
    eig = eig[eig > 1e-13]
    return float(-sum(eig * np.log(eig)))


def tn(a):
    return float(sum(np.abs(np.linalg.eigvalsh((a + a.conj().T) / 2))))


def partial(a, keep, n):
    keep = list(keep)
    traced = [j for j in range(n) if j not in keep]
    order = keep + traced
    tensor = a.reshape([2] * (2 * n))
    tensor = tensor.transpose(order + [n + j for j in order])
    da, db = 2 ** len(keep), 2 ** len(traced)
    return np.trace(tensor.reshape(da, db, da, db), axis1=1, axis2=3)


def destructively_measure(a, v, n):
    keep = [j for j in range(n) if j != v]
    order = keep + [v]
    tensor = a.reshape([2] * (2 * n))
    tensor = tensor.transpose(order + [n + j for j in order])
    tensor = tensor.reshape(2 ** (n - 1), 2, 2 ** (n - 1), 2)
    out = []
    for effect in POVM:
        block = np.einsum("ajbk,kj->ab", tensor, effect)
        probability = float(np.trace(block).real)
        assert probability > 0
        out.append((probability, block / probability))
    assert abs(sum(p for p, _ in out) - 1) < 1e-10
    return out


def conditional_information(ensemble, light_position, h, n):
    before = sum(prob * entropy(partial(a, range(h), n))
                 for prob, a in ensemble)
    after = 0
    for prob, a in ensemble:
        for p, b in destructively_measure(a, light_position, n):
            after += prob * p * entropy(partial(b, range(h), n - 1))
    return max(0.0, before - after)


def check_tomography():
    tested = 0
    max_reconstruction_ratio = 0
    max_pinsker_ratio = 0
    for hub_qubits in [1, 2, 3]:
        dh = 2 ** hub_qubits
        for _ in range(80):
            a = state(2 * dh)
            ah = partial(a, range(hub_qubits), hub_qubits + 1)
            av = partial(a, [hub_qubits], hub_qubits + 1)
            delta = a - np.kron(ah, av)
            measured = destructively_measure(a, hub_qubits, hub_qubits + 1)
            outnorm = sum(p * tn(b - ah) for p, b in measured)
            information = entropy(ah) - sum(p * entropy(b) for p, b in measured)
            assert tn(delta) <= 3 * outnorm + 1e-9
            assert outnorm ** 2 <= 2 * information + 1e-9
            max_reconstruction_ratio = max(max_reconstruction_ratio,
                                           tn(delta) / (3 * outnorm))
            max_pinsker_ratio = max(max_pinsker_ratio,
                                    outnorm ** 2 / (2 * information))
            tested += 1
    return dict(instances=tested, max_reconstruction_ratio=max_reconstruction_ratio,
                max_pinsker_ratio=max_pinsker_ratio)


def check_entropy_chain():
    records = []
    for _ in range(12):
        h, n = 1, 4
        initial = state(2 ** n)
        ensemble = [(1.0, initial)]
        information = []
        for _stage in range(3):
            values = [conditional_information(ensemble, v, h, n)
                      for v in range(h, n)]
            chosen = h + int(np.argmax(values))
            information.append(max(values))
            nxt = []
            for prob, a in ensemble:
                for p, b in destructively_measure(a, chosen, n):
                    nxt.append((prob * p, b))
            ensemble = nxt
            n -= 1
        initial_entropy = entropy(partial(initial, [0], 4))
        assert sum(information) <= initial_entropy + 1e-9
        assert min(information) <= h * math.log(2) / 3 + 1e-9
        records.append(dict(increments=information, total=sum(information),
                            initial_hub_entropy=initial_entropy))
    return dict(instances=len(records), records=records)


def check_penalty():
    tested = 0
    maximum_ratio = 0
    for _ in range(500):
        ah, al = state(2), state(2)
        hub = np.array([np.trace(p @ ah).real for p in PAULIS])
        light = np.array([np.trace(p @ al).real for p in PAULIS])
        coeff = rng.normal(size=(3, 3))
        y = rng.uniform(-1, 1, size=3)
        w = float(np.abs(coeff).sum())
        actual = float(hub @ coeff @ light)
        surrogate = float(y @ coeff @ light)
        bound = w * float(max(abs(hub - y)))
        assert abs(actual - surrogate) <= bound + 1e-10
        maximum_ratio = max(maximum_ratio, abs(actual - surrogate) / bound)
        tested += 1
    return dict(instances=tested, maximum_ratio=maximum_ratio)


def ceil_fraction(q):
    return (q.numerator + q.denominator - 1) // q.denominator


def check_exact_ledger():
    records = []
    for c in [1, 2, 15, 30]:
        for eps in [Fraction(1), Fraction(1, 2), Fraction(1, 10)]:
            a = ceil_fraction((1024 * c / eps) ** 2)
            r = ceil_fraction(128 * a * c / eps)
            j = ceil_fraction(128 * c / eps)
            middle = Fraction(2 * c, j)
            deletion = Fraction(2 * a * c, r)
            assert middle <= eps / 64
            assert deletion <= eps / 64
            # log(2) <= 1 makes this a rational sufficient condition.
            rounding_squared = Fraction(18 * c * c, a)
            assert rounding_squared <= (eps / 64) ** 2
            total = 2 * middle + 2 * deletion + 3 * eps / 64
            assert total <= 7 * eps / 64 < eps
            records.append(dict(c=c, epsilon=str(eps), A=a, R=r, J=j,
                                total_fraction_of_epsilon=str(total / eps)))
    return dict(instances=len(records), records=records)


def check_degree_dependence():
    # Source p=1, k=2 explicit constants, using maximal layer count 2d-1.
    rows = []
    for d in range(1, 51):
        layers = 2 * d - 1
        source_n = layers * 2 ** (layers + 1)
        s = 2 ** (layers + 1) + 2 + 4 * d
        aa = d * (s + 2)
        bb = 2 * aa * aa + 4 * d * aa + 2 * source_n * source_n
        cc = Fraction(d * bb, 3)
        assert aa <= 5 * d * 4 ** d
        assert source_n <= 2 * d * 4 ** d
        assert cc <= 26 * d ** 3 * 16 ** d
        rows.append(dict(degree=d, C_numerator=cc.numerator,
                         C_denominator=cc.denominator))
    return dict(instances=len(rows), rows=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = dict(
        purpose="Finite checks, not an implementation or formal verification of the asymptotic solver",
        seed=SEED,
        tomography=check_tomography(),
        entropy_chain=check_entropy_chain(),
        moment_penalty=check_penalty(),
        exact_error_ledger=check_exact_ledger(),
        source_degree_constants=check_degree_dependence(),
        status="all checks passed",
    )
    destination = args.output or Path(__file__).with_name("quantum_verification.json")
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: (v["instances"] if isinstance(v, dict) and "instances" in v else v)
                      for k, v in report.items()}, indent=2))


if __name__ == "__main__":
    main()
