#!/usr/bin/env python3
"""Independent reference checks for forests, local approximation, and jets.

All enumerative and matrix-identity checks use exact arithmetic. Floating
decimal strings are used only to display or compare log values against a
high-precision reference. No fast matrix multiplication is implemented.
"""
from __future__ import annotations

from fractions import Fraction as F
import json
import math
from pathlib import Path
import random
import time

import mpmath as mp
import sympy as sp


def cylinder_graph(r):
    b = 4*r + 1
    n = (2*r + 1)*b
    edges = []
    # Level indices 0,...,2r correspond to heights -r,...,r.
    for level in range(2*r + 1):
        if level != r:
            edges += [(level*b+j, level*b+(j+1)%b) for j in range(b)]
    for level in range(2*r):
        edges += [(level*b+j, (level+1)*b+j) for j in range(b)]
    degree = [0]*n
    for u, v in edges:
        degree[u] += 1
        degree[v] += 1
    assert len(edges) == 4*r*b
    assert max(degree) <= 4
    assert len(set(tuple(sorted(e)) for e in edges)) == len(edges)
    return b, n, edges


def rational_matrix(n, edges, weights, eta):
    Q = sp.eye(n)
    for (u, v), c in zip(edges, weights):
        w = sp.Rational(eta.numerator, eta.denominator)*sp.Rational(c.numerator, c.denominator)
        Q[u, u] += w
        Q[v, v] += w
        Q[u, v] -= w
        Q[v, u] -= w
    return Q


def forest_polynomial(n, edges, distinguished=0):
    """Enumerate every acyclic edge subset by a rollback disjoint-set search."""
    parent = list(range(n))
    size = [1]*n
    coefficients = [0]*n
    using_edge = [0]*n
    count = 0

    def find(v):
        while parent[v] != v:
            v = parent[v]
        return v

    def visit(pos, k, roots_product, selected):
        nonlocal count
        if pos == len(edges):
            coefficients[k] += roots_product
            if selected:
                using_edge[k] += roots_product
            count += 1
            return
        visit(pos+1, k, roots_product, selected)
        u, v = map(find, edges[pos])
        if u == v:
            return
        if size[u] < size[v]:
            u, v = v, u
        su, sv = size[u], size[v]
        parent[v] = u
        size[u] = su + sv
        visit(pos+1, k+1, (roots_product // su // sv)*(su+sv),
              selected or pos == distinguished)
        parent[v] = v
        size[u] = su

    visit(0, 0, 1, False)
    return coefficients, using_edge, count


def check_forests():
    start = time.perf_counter()
    _, n, edges = cylinder_graph(1)
    coefficients, edge_coefficients, count = forest_polynomial(n, edges)
    eta, c = F(1, 8), F(3, 2)
    q = eta*c
    Z = sum((F(v)*q**k for k, v in enumerate(coefficients)), F(0))
    Zedge = sum((F(v)*q**k for k, v in enumerate(edge_coefficients)), F(0))
    Q = rational_matrix(n, edges, [c]*len(edges), eta)
    determinant = Q.det(method='domain-ge')
    assert determinant == sp.Rational(Z.numerator, Z.denominator)
    inverse = Q.inv()
    u, v = edges[0]
    variance = inverse[u,u] + inverse[v,v] - 2*inverse[u,v]
    probability = sp.Rational(q.numerator, q.denominator)*variance
    p_enum = Zedge/Z
    assert probability == sp.Rational(p_enum.numerator, p_enum.denominator)
    return {
        'r': 1, 'vertices': n, 'edges': len(edges),
        'edge_subsets_in_search_space': 2**len(edges),
        'acyclic_edge_subsets_enumerated': count,
        'rooted_forest_coefficients_by_edge_count': coefficients,
        'eta': str(eta), 'uniform_conductance': str(c),
        'exact_partition_function': str(Z),
        'exact_distinguished_edge_probability': str(p_enum),
        'determinant_identity': True, 'edge_probability_identity': True,
        'seconds': round(time.perf_counter()-start, 3),
    }


def approximate_loga(a, tolerance):
    """Rational atanh series with an exact tail certificate."""
    z = (a-1)/(a+1)
    power = z
    result = F(0)
    j = 0
    while True:
        result += 2*power/(2*j+1)
        remainder = 2*power*z*z/((2*j+3)*(1-z*z))
        if remainder <= tolerance:
            return result, remainder, j+1
        power *= z*z
        j += 1


def local_approximation(r, weights, eta, epsilon):
    """The proved local-array algorithm, with exact rational arithmetic.

    Original diagonal entries are kept in every local window. Windows
    use canonical cyclic coordinates, with no duplicate wrapped vertices.
    """
    b, n, edges = cylinder_graph(r)
    neighbors = [[] for _ in range(n)]
    degrees = [F(0) for _ in range(n)]
    for eid, ((u,v), c) in enumerate(zip(edges, weights)):
        neighbors[u].append((v,c,eid))
        neighbors[v].append((u,c,eid))
        degrees[u] += c
        degrees[v] += c
    a = 1 + 8*eta
    rho = 1 - 1/a
    K = 0
    while max(F(2), a)*rho**(K+1) > epsilon/2:
        K += 1
    diagT = [1-(1+eta*dv)/a for dv in degrees]
    assert all(x >= 0 for x in diagT)
    for v in range(n):
        assert diagT[v] + sum((eta*c/a for _,c,_ in neighbors[v]),F(0)) == rho

    covariance_diag = [F(0)]*n
    covariance_edges = [F(0)]*len(edges)
    trace_sums = [F(0)]*(K+1)
    scalar_updates = 0
    max_window = 0

    for source in range(n):
        level0, j0 = divmod(source, b)
        low, high = max(0,level0-K), min(2*r,level0+K)
        full_circle = 2*K+1 >= b
        start_col = 0 if full_circle else (j0-K) % b
        ncols = b if full_circle else 2*K+1

        def local_index(global_id):
            level, j = divmod(global_id, b)
            col = (j-start_col) % b
            if low <= level <= high and col < ncols:
                return (level-low)*ncols + col
            return None

        vertices = [level*b+(start_col+col)%b
                    for level in range(low,high+1) for col in range(ncols)]
        max_window = max(max_window,len(vertices))
        assert len(vertices) <= (2*K+1)**2
        source_index = local_index(source)
        transition = []
        for v in vertices:
            row = [(local_index(v),diagT[v])]
            for w,c,_ in neighbors[v]:
                iw = local_index(w)
                if iw is not None:
                    row.append((iw,eta*c/a))
            transition.append(row)
        power = [F(0)]*len(vertices)
        power[source_index] = F(1)
        local_sum = list(power)
        for k in range(1,K+1):
            new = [F(0)]*len(vertices)
            for iv,row in enumerate(transition):
                if power[iv]:
                    for iw,value in row:
                        new[iw] += value*power[iv]
                        scalar_updates += 1
            power = new
            trace_sums[k] += power[source_index]
            local_sum = [x+y for x,y in zip(local_sum,power)]
        covariance_diag[source] = local_sum[source_index]/a
        for target,_,eid in neighbors[source]:
            if source == edges[eid][0]:
                it = local_index(target)
                covariance_edges[eid] = F(0) if it is None else local_sum[it]/a

    variances = [covariance_diag[u]+covariance_diag[v]-2*covariance_edges[eid]
                 for eid,(u,v) in enumerate(edges)]
    loga, log_tail, log_terms = approximate_loga(a,epsilon/2)
    free_energy = loga - sum((trace_sums[k]/(n*k) for k in range(1,K+1)),F(0))
    inverse_bound = rho**(K+1)
    trace_bound = a*rho**(K+1)/(K+1)
    return {
        'K': K, 'variances': variances, 'covariance_diag': covariance_diag,
        'covariance_edges': covariance_edges, 'free_energy': free_energy,
        'variance_error_bound': 2*inverse_bound,
        'entry_error_bound': inverse_bound,
        'free_energy_error_bound': trace_bound+log_tail,
        'log_series_terms': log_terms, 'max_window_vertices': max_window,
        'scalar_multiply_add_updates': scalar_updates,
    }


def mp_fraction(q):
    return mp.mpf(q.numerator)/q.denominator


def check_approximations():
    mp.mp.dps = 80
    output = []
    for r in [1,2]:
        _, n, edges = cylinder_graph(r)
        weights = [F(5,4)+F((7*i)%11,20) for i in range(len(edges))]
        assert all(1<c<2 for c in weights)
        eta = F(1,32)
        Q = rational_matrix(n,edges,weights,eta)
        inverse = Q.inv()
        exact_var = [inverse[u,u]+inverse[v,v]-2*inverse[u,v] for u,v in edges]
        determinant = Q.det(method='domain-ge')
        free_ref = mp.log(mp.mpf(str(determinant.p))/mp.mpf(str(determinant.q)))/n
        for tolerance in [F(1,50),F(1,500)]:
            approx = local_approximation(r,weights,eta,tolerance)
            error = max(abs(sp.Rational(x.numerator,x.denominator)-y)
                        for x,y in zip(approx['variances'],exact_var))
            bound = approx['variance_error_bound']
            assert error <= sp.Rational(bound.numerator,bound.denominator)
            free_error = abs(mp_fraction(approx['free_energy'])-free_ref)
            assert free_error <= mp_fraction(approx['free_energy_error_bound']) + mp.mpf('1e-70')
            assert bound <= tolerance
            assert approx['free_energy_error_bound'] <= tolerance
            output.append({
                'r':r, 'vertices':n, 'epsilon':str(tolerance), 'K':approx['K'],
                'max_variance_error':float(error),
                'certified_variance_error_bound':str(bound),
                'free_energy_error':float(free_error),
                'certified_free_energy_error_bound':str(approx['free_energy_error_bound']),
                'max_window_vertices':approx['max_window_vertices'],
                'scalar_multiply_add_updates':approx['scalar_multiply_add_updates'],
                'exact_rational_local_powers':True,
            })
    return output


def check_matrix_product_extraction():
    rng = random.Random(20261202)
    checks = 0
    for m in range(1,5):
        for _ in range(8):
            A = sp.Matrix(m,m,[rng.randrange(-3,4) for _ in range(m*m)])
            B = sp.Matrix(m,m,[rng.randrange(-3,4) for _ in range(m*m)])
            EA, EB = sp.zeros(3*m),sp.zeros(3*m)
            EA[:m,m:2*m],EA[m:2*m,:m] = A,A.T
            EB[m:2*m,2*m:],EB[2*m:,m:2*m] = B,B.T
            mixed = EA*EB+EB*EA
            assert mixed[:m,2*m:] == A*B
            checks += 1
    return {'exact_integer_matrix_instances':checks,'largest_product_side':4,'status':'passed'}


def main():
    root = Path(__file__).resolve().parent.parent
    for r in range(1,21):
        cylinder_graph(r)
    print('Enumerating all rooted forests on H_1...',flush=True)
    forests = check_forests()
    print('Checking exact local powers and certified error bounds...',flush=True)
    approximation = check_approximations()
    matrix = check_matrix_product_extraction()
    result = {'status':'passed','graph_count_sizes_checked':20,'forest':forests,
              'approximation':approximation,'matrix_product_extraction':matrix}
    (root/'verification/reference_checks.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
