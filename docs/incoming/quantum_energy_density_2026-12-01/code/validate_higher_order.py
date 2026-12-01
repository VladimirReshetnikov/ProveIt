#!/usr/bin/env python3
"""Small-instance checks of the rational fourth-order composition.

This is numerical validation, not a proof of an asymptotic estimate.
The rational-base part additionally verifies local inverses and positive
Gershgorin lower bounds using exact rational arithmetic.
Requires numpy, scipy, and sympy. Matplotlib is optional for the plot.
"""
from __future__ import annotations
import argparse
import json
from pathlib import Path
import numpy as np
from scipy.linalg import expm
import sympy as sp

I = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.diag([1, -1]).astype(complex)


def embed(local, sites, n):
    sites = tuple(sites)
    outside = [i for i in range(n) if i not in sites]
    size = 1 << n
    result = np.zeros((size, size), dtype=complex)
    bits = [[(v >> (n-1-i)) & 1 for i in range(n)] for v in range(size)]
    local_ids = [sum(bits[v][i] << (len(sites)-1-j)
                     for j, i in enumerate(sites)) for v in range(size)]
    for row in range(size):
        for col in range(size):
            if all(bits[row][i] == bits[col][i] for i in outside):
                result[row, col] = local[local_ids[row], local_ids[col]]
    return result


def make_terms(n):
    rng = np.random.default_rng(91027+n)
    terms = []
    for i in range(n):
        c = rng.normal(size=3)
        c /= np.linalg.norm(c)
        local = 0.7 * sum(a*b for a, b in zip(c, (X, Y, Z)))
        terms.append(((i,), local))
    edges = {(min(i, (i+1) % n), max(i, (i+1) % n)) for i in range(n)}
    for u, v in sorted(edges):
        local = (0.39*np.kron(X, X)+0.43*np.kron(Y, Z)
                 -0.31*np.kron(Z, Y))
        local /= max(1., np.linalg.norm(local, 2))
        terms.append(((u, v), local))
    layers, supports = [], []
    for index, (sites, _) in enumerate(terms):
        sites = set(sites)
        for j, used in enumerate(supports):
            if sites.isdisjoint(used):
                used.update(sites)
                layers[j].append(index)
                break
        else:
            layers.append([index])
            supports.append(set(sites))
    return terms, layers


def hlog(matrix):
    matrix = (matrix+matrix.conj().T)/2
    values, vectors = np.linalg.eigh(matrix)
    if values[0] <= 0:
        raise ValueError('Nonpositive matrix in logarithm')
    return (vectors*np.log(values)) @ vectors.conj().T


def s2(layer_hamiltonians, t):
    q = np.eye(layer_hamiltonians[0].shape[0], dtype=complex)
    for h in layer_hamiltonians:
        q = q @ expm(-t*h/2)
    return q @ q.conj().T


def s4(layer_hamiltonians, t):
    # q=4 and a=1/6: A^4 B A^4, with B=S_2(-t/3).
    a = s2(layer_hamiltonians, t/6)
    b = s2(layer_hamiltonians, -t/3)
    fourth = np.linalg.matrix_power(a, 4)
    result = fourth @ b @ fourth
    return (result+result.conj().T)/2


def rational_base(local_h, t, bits):
    target = expm(-t*local_h/12)
    scale = 1 << bits
    real_int = np.rint(target.real*scale).astype(np.int64)
    imag_int = np.rint(target.imag*scale).astype(np.int64)
    size = local_h.shape[0]
    exact = sp.Matrix(size, size, lambda i, j:
                      sp.Rational(int(real_int[i, j]), scale)
                      + sp.I*sp.Rational(int(imag_int[i, j]), scale))
    assert exact == exact.conjugate().T
    lower = min(sp.re(exact[i, i])-
                sum(abs(sp.re(exact[i, j]))+abs(sp.im(exact[i, j]))
                    for j in range(size) if j != i)
                for i in range(size))
    assert lower > 0
    inverse = exact.inv().applyfunc(sp.simplify)
    inverse_check = exact*inverse-sp.eye(size)
    assert all(sp.simplify(entry) == 0 for entry in inverse_check)
    base = np.array(exact.tolist(), dtype=complex)
    inverse_square = np.array((inverse*inverse).tolist(), dtype=complex)
    effective = -12*hlog(base)/t
    return base, inverse_square, effective, float(lower)


def rational_s4(terms, layers, n, t, bits):
    base, inverse_square, nearby, lower_bounds = [], [], [], []
    local_errors = []
    for sites, local_h in terms:
        r, inv2, hprime, lower = rational_base(local_h, t, bits)
        base.append(embed(r, sites, n))
        inverse_square.append(embed(inv2, sites, n))
        nearby.append(embed(hprime, sites, n))
        lower_bounds.append(lower)
        local_errors.append(float(np.linalg.norm(hprime-local_h, 2)))
    size = 1 << n
    q_positive = np.eye(size, dtype=complex)
    q_negative = np.eye(size, dtype=complex)
    for layer in layers:
        for index in layer:
            q_positive = q_positive @ base[index]
            q_negative = q_negative @ inverse_square[index]
    a = q_positive @ q_positive.conj().T
    b = q_negative @ q_negative.conj().T
    a4 = np.linalg.matrix_power(a, 4)
    result = a4 @ b @ a4
    result = (result+result.conj().T)/2
    layer_hprime = [sum(nearby[i] for i in layer) for layer in layers]
    direct = s4(layer_hprime, t)
    hprime = sum(nearby)
    heff = -hlog(result)/t
    return dict(n=n, t=t, bits=bits,
                minimum_exact_gershgorin_lower_bound=min(lower_bounds),
                exact_local_inverses_verified=True,
                minimum_product_eigenvalue=float(np.linalg.eigvalsh(result)[0]),
                maximum_local_hamiltonian_perturbation=max(local_errors),
                nearby_hamiltonian_identity_error=float(np.linalg.norm(result-direct, 2)),
                effective_error_relative_to_nearby_H=float(np.linalg.norm(heff-hprime, 2)),
                nearby_error_over_n_t4=float(np.linalg.norm(heff-hprime, 2)/(n*t**4)))


def run():
    ordinary, rational = [], []
    times = [0.16, 0.12, 0.08, 0.06, 0.04]
    for n in [2, 3, 4]:
        terms, layers = make_terms(n)
        full_terms = [embed(local, sites, n) for sites, local in terms]
        layer_h = [sum(full_terms[i] for i in layer) for layer in layers]
        h = sum(full_terms)
        previous = None
        for t in times:
            p = s4(layer_h, t)
            error = float(np.linalg.norm(-hlog(p)/t-h, 2))
            record = dict(n=n, t=t, effective_hamiltonian_error=error,
                          error_over_n_t4=error/(n*t**4),
                          minimum_product_eigenvalue=float(np.linalg.eigvalsh(p)[0]))
            if previous is not None:
                record['observed_order_from_previous_t'] = float(
                    np.log(previous['effective_hamiltonian_error']/error)/
                    np.log(previous['t']/t))
            ordinary.append(record)
            previous = record
            rational.append(rational_s4(terms, layers, n, t, 20))
    result = dict(description=__doc__, unrounded_order_four=ordinary,
                  common_rational_base=rational,
                  summary=dict(
                    max_error_over_n_t4=max(x['error_over_n_t4'] for x in ordinary),
                    min_observed_order=min(x['observed_order_from_previous_t']
                                           for x in ordinary
                                           if 'observed_order_from_previous_t' in x),
                    max_observed_order=max(x['observed_order_from_previous_t']
                                           for x in ordinary
                                           if 'observed_order_from_previous_t' in x),
                    max_nearby_identity_error=max(x['nearby_hamiltonian_identity_error']
                                                 for x in rational),
                    all_exact_local_inverse_and_positivity_checks_passed=True,
                    all_products_numerically_positive=all(x['minimum_product_eigenvalue']>0
                                                          for x in ordinary+rational)))
    return result


def plot(result, path):
    try:
        import matplotlib
        matplotlib.use('Agg')
        import matplotlib.pyplot as plt
    except ImportError:
        return
    plt.rcParams.update({'font.family': 'DejaVu Sans', 'font.size': 10})
    fig, ax = plt.subplots(figsize=(6.4, 4.0))
    for n, color in [(2, '#126E82'), (3, '#B3541E'), (4, '#6750A4')]:
        rows = [x for x in result['unrounded_order_four'] if x['n']==n]
        ax.loglog([x['t'] for x in rows],
                  [x['effective_hamiltonian_error']/n for x in rows],
                  'o-', color=color, label=f'{n} qubits')
    ts = np.array([0.04, 0.16])
    ax.loglog(ts, 0.0004*ts**4, '--', color='#555555', label=r'Reference $0.0004\,\tau^4$')
    ax.set_xlabel(r'Imaginary-time step $\tau$')
    ax.set_ylabel(r'$\|H_{\mathrm{eff}}-H\|/n$')
    ax.set_title('Fourth-order effective-energy error')
    ax.grid(True, which='both', color='#eeeeee')
    ax.legend(frameon=False)
    fig.tight_layout()
    fig.savefig(path)
    plt.close(fig)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', default=str(Path(__file__).with_name('higher_order_validation.json')))
    parser.add_argument('--plot', default=None)
    args = parser.parse_args()
    data = run()
    Path(args.output).write_text(json.dumps(data, indent=2)+'\n')
    if args.plot:
        plot(data, args.plot)
    print(json.dumps(data['summary'], indent=2))
