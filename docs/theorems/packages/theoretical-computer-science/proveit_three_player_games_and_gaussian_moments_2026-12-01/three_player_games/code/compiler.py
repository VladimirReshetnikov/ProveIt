#!/usr/bin/env python3
"""Exact compiler for rational quadratic systems -> 3-player team games.

All game coefficients use fractions.Fraction. This implements the constructive
reduction in three_player_games.tex; it does not decide rational feasibility.
An optional full multiset-indexed tensor specifies every pure profile payoff.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
from collections import Counter
from fractions import Fraction as F
from pathlib import Path


def clean(p):
    return {m: c for m, c in p.items() if c}


def add(*polys):
    out = {}
    for p in polys:
        for m, c in p.items():
            out[m] = out.get(m, F(0)) + c
    return clean(out)


def scale(p, c):
    c = F(c)
    return clean({m: c*v for m, v in p.items()})


def mul(p, q):
    out = {}
    for m, c in p.items():
        for n, d in q.items():
            key = tuple(sorted(m+n))
            out[key] = out.get(key, F(0)) + c*d
    return clean(out)


def power(p, exponent):
    out = {(): F(1)}
    for _ in range(exponent):
        out = mul(out, p)
    return out


def variable(i):
    return {(i,): F(1)}


def evaluate(poly, values):
    out = values[0]*0 if values else F(0)
    for monomial, coefficient in poly.items():
        term = coefficient
        for i in monomial:
            term = term*values[i]
        out = out + term
    return out


def derivative(poly, index):
    out = {}
    for m, c in poly.items():
        multiplicity = m.count(index)
        if multiplicity:
            rest = list(m)
            rest.remove(index)
            key = tuple(rest)
            out[key] = out.get(key, F(0)) + multiplicity*c
    return clean(out)


def encode_poly(poly):
    return [[str(c), list(m)] for m, c in sorted(poly.items())]


def decode_poly(rows):
    return add(*[{tuple(m): F(c)} for c, m in rows])


def read_problem(data):
    n = data['nvars']
    if not isinstance(n, int) or n < 1:
        raise ValueError('nvars must be a positive integer')
    if not data['quadratics']:
        raise ValueError('supply a nonempty list of quadratics')
    qs = []
    for rows in data['quadratics']:
        q = {}
        for c, alpha in rows:
            if len(alpha) != n or any(not isinstance(e, int) or e < 0 for e in alpha):
                raise ValueError('invalid exponent vector')
            if sum(alpha) > 2:
                raise ValueError('input degree exceeds two')
            m = tuple(i for i, e in enumerate(alpha) for _ in range(e))
            q = add(q, {m: F(c)})
        qs.append(q)
    epsilon = F(data.get('epsilon', '1/4'))
    eta = F(data.get('eta', '1/16'))
    if not 0 < epsilon <= 1 or not 0 < eta <= F(1, 4):
        raise ValueError('require 0 < epsilon <= 1 and 0 < eta <= 1/4')
    return n, qs, epsilon, eta


def compact_system(n, qs):
    # X = (t, h[0:n], w[0:4], zeta, v[0:4]).
    d = n+10
    zeta = n+5
    residuals = []
    for q in qs:
        residuals.append(add(*[
            {tuple(sorted((0,)*(2-len(m))+tuple(j+1 for j in m))): c}
            for m, c in q.items()
        ]))
    residuals.append(add({(0,): F(1)}, { (j,j): F(-1) for j in range(1, n+5)}))
    residuals.append({(0,): F(2), (zeta,zeta): F(2), (): F(-1)})
    return d, residuals, zeta


def compile_problem(data, materialize_tensor=True):
    n, qs, epsilon, eta = read_problem(data)
    d, residuals, zeta = compact_system(n, qs)
    m = len(residuals)
    k = d+3*(m+1)
    N = 2*k
    radius = epsilon/(4*k)
    raw_q0 = add({(j,j): F(1) for j in range(d)}, {(): -radius**2})
    scales = [F(1, 64*k*(d+1))]
    Q = [scale(raw_q0, scales[0])]
    for residual in residuals:
        raw = {mon: c/radius**len(mon) for mon, c in residual.items()}
        c_norm = sum(abs(c) for c in raw.values())
        lam = F(1, 64*k)/max(F(1), c_norm)
        scales.append(lam)
        Q.append(scale(raw, lam))

    G = {}
    gates = []
    for i, q in enumerate(Q):
        a,b,c = d+3*i, d+3*i+1, d+3*i+2
        gates.append((a,b,c))
        G = add(G, {(a,a): F(-1,2), (c,c): F(-1), (a,b,b): F(1),
                    (a,a,c): F(1), (b,b): F(-1)},
                mul(variable(b), q))

    S = {(j,): F(1) for j in range(N)}
    S2 = mul(S,S)
    S3 = mul(S2,S)
    differences = [ {(2*j,): F(1), (2*j+1,): F(-1)} for j in range(k)]
    masses = [{(2*j,): F(1), (2*j+1,): F(1)} for j in range(k)]
    s_powers = [{(): F(1)}, S, S2, S3]
    H = {}
    for monomial, coeff in G.items():
        expanded = {(): coeff}
        for j in monomial:
            expanded = mul(expanded, differences[j])
        H = add(H, mul(expanded, s_powers[3-len(monomial)]))
    M = 20*k
    sum_mass_sq = add(*[mul(s,s) for s in masses])
    H = add(H, scale(mul(S,sum_mass_sq), -M), scale(S3,F(M,k)))
    B = max(F(1), sum(abs(c) for c in H.values()))
    normalization = eta/B

    artifact = {
        'format': 'three_player_anonymous_team_game_v1',
        'source_problem': data,
        'nvars': n, 'source_equations': len(qs), 'compact_dimension': d,
        'compact_residual_count': m, 'pair_count': k, 'actions': N,
        'players': 3, 'epsilon': str(epsilon), 'eta': str(eta),
        'radius': str(radius), 'mass_penalty': M,
        'coefficient_l1_bound_B': str(B), 'payoff_scale': str(normalization),
        'payoff_shift': '1/2',
        'compact_coordinates': ['t']+[f'h{i+1}' for i in range(n)]+
            [f'w{i+1}' for i in range(4)]+['zeta']+[f'v{i+1}' for i in range(4)],
        'compact_residuals': [encode_poly(p) for p in residuals],
        'gate_indices': gates,
        'residual_scales': [str(x) for x in scales],
        'scaled_residuals_Q': [encode_poly(p) for p in Q],
        'cubic_G_in_differences': encode_poly(G),
        'homogeneous_cubic_monomials': len(H),
        'tensor_entries': math.comb(N+2,3),
        'tensor_convention': 'Entry indexed by sorted zero-based action triple; every player receives it.',
        'real_witness': {'field':'Q(sqrt(2))',
            'pair_masses': str(F(1,k)),
            'nonzero_difference_coordinates': {
                str(zeta): ['0', str(radius/2)],
                str(n+6): ['0', str(radius/2)]}},
        'rational_decoding': 'X_j=(p[2j]-p[2j+1])/radius; Y_j=X_(j+1)/X_0',
        'scope': 'The compiler does not decide rational solvability or prove the accepted upstream theorem.'
    }
    tensor = None
    if materialize_tensor:
        tensor = []
        for alpha in itertools.combinations_with_replacement(range(N), 3):
            denominator = math.prod(math.factorial(c) for c in Counter(alpha).values())
            orbit_size = 6//denominator
            value = F(1,2)+normalization*H.get(alpha,F(0))/orbit_size
            tensor.append([list(alpha), str(value)])
    return artifact, tensor, {'Q':Q, 'G':G, 'H':H, 'residuals':residuals,
                             'radius':radius, 'normalization':normalization, 'B':B}


def write_json(path, value):
    Path(path).parent.mkdir(parents=True,exist_ok=True)
    Path(path).write_text(json.dumps(value,indent=2)+'\n')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('input')
    p.add_argument('--output',required=True)
    p.add_argument('--tensor')
    args = p.parse_args()
    data = json.loads(Path(args.input).read_text())
    artifact, tensor, _ = compile_problem(data, materialize_tensor=bool(args.tensor))
    write_json(args.output, artifact)
    if args.tensor:
        write_json(args.tensor, {'actions':artifact['actions'],'players':3,
            'convention':artifact['tensor_convention'],'entries':tensor})
    print(json.dumps({'actions':artifact['actions'], 'tensor_entries':artifact['tensor_entries'],
                      'output':args.output,'tensor':args.tensor},indent=2))


if __name__ == '__main__':
    main()
