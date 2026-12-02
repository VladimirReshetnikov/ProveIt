#!/usr/bin/env python3
"""Exact finite checks for the Specht-oracle discrimination paper.

Standard-library only. Characters are computed by Murnaghan--Nakayama,
independently checked by row orthogonality and the hook-length formula.
These finite checks do not prove the imported universal-square theorem.
"""
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from math import factorial, prod, log
from pathlib import Path
import json


@lru_cache(None)
def partitions(n, ceiling=None):
    if n == 0:
        return ((),)
    if ceiling is None:
        ceiling = n
    return tuple((a,) + tail for a in range(min(n, ceiling), 0, -1)
                 for tail in partitions(n - a, a))


def cells(lam):
    return {(i, j) for i, width in enumerate(lam) for j in range(width)}


@lru_cache(None)
def rim_removals(lam, k):
    source = cells(lam)
    ans = []
    for nu in partitions(sum(lam) - k):
        if len(nu) > len(lam) or any(x > lam[i] for i, x in enumerate(nu)):
            continue
        skew = source - cells(nu)
        if not skew:
            continue
        if any({(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} <= skew
               for i, j in skew):
            continue
        reached = {next(iter(skew))}
        todo = list(reached)
        while todo:
            i, j = todo.pop()
            for v in ((i - 1, j), (i + 1, j), (i, j - 1), (i, j + 1)):
                if v in skew and v not in reached:
                    reached.add(v)
                    todo.append(v)
        if reached == skew:
            ans.append((nu, (-1) ** (len({i for i, _ in skew}) - 1)))
    return tuple(ans)


@lru_cache(None)
def character(lam, cycle):
    if not cycle:
        return int(not lam)
    return sum(sign * character(nu, cycle[1:])
               for nu, sign in rim_removals(lam, cycle[0]))


def hook_dimension(lam):
    hooks = [lam[i] - j + sum(x > j for x in lam[i + 1:])
             for i, width in enumerate(lam) for j in range(width)]
    return factorial(sum(lam)) // prod(hooks)


def conjugate(lam):
    return tuple(sum(x >= j for x in lam) for j in range(1, lam[0] + 1))


@lru_cache(None)
def table(n):
    ps = partitions(n)
    order = factorial(n)
    class_sizes = []
    for cycle in ps:
        z = prod(j ** count * factorial(count)
                 for j, count in Counter(cycle).items())
        class_sizes.append(order // z)
    chars = [[character(lam, cycle) for cycle in ps] for lam in ps]
    dims = [hook_dimension(lam) for lam in ps]
    assert sum(d * d for d in dims) == order
    for i, row in enumerate(chars):
        assert row[-1] == dims[i]
        for j in range(i + 1):
            assert sum(s * a * b for s, a, b in zip(class_sizes, row, chars[j])) == (order if i == j else 0)
    return ps, class_sizes, chars, dims


def multiplicities(n, lam, k):
    ps, sizes, chars, dims = table(n)
    row = chars[ps.index(lam)]
    order = factorial(n)
    ms = []
    for char in chars:
        numerator = sum(s * a ** k * b for s, a, b in zip(sizes, row, char))
        assert numerator % order == 0
        ms.append(numerator // order)
    assert all(m >= 0 for m in ms)
    assert sum(d * m for d, m in zip(dims, ms)) == hook_dimension(lam) ** k
    return ms


def exact_ancilla(dims, ms):
    if any(m == 0 for m in ms):
        return None
    return max((d + m - 1) // m for d, m in zip(dims, ms))


def inspect(n, lam):
    ps, sizes, chars, dims = table(n)
    d = hook_dimension(lam)
    ms = {k: multiplicities(n, lam, k) for k in (1, 2, 3, 4)}
    frontier = {}
    for k in (1, 2, 3, 4):
        frontier[k] = {
            'unlimited_ancilla_success': str(Fraction(sum(x*x for x,m in zip(dims,ms[k]) if m), factorial(n))),
            'ancilla_free_success': str(Fraction(sum(x*min(x,m) for x,m in zip(dims,ms[k])), factorial(n))),
            'minimum_exact_ancilla': exact_ancilla(dims, ms[k]),
        }
    if all(ms[2]):
        assert frontier[4]['minimum_exact_ancilla'] == 1
        assert frontier[3]['minimum_exact_ancilla'] <= (max(dims) + d - 1)//d
    return {
        'n': n, 'partition': lam, 'dimension': d,
        'one_query_unlimited': str(Fraction(d*d, factorial(n))),
        'dimension_lower_bound_for_two_query_ancilla': (factorial(n)+d*d-1)//(d*d),
        'frontier': frontier,
        'missing_square_constituents': [ps[i] for i,m in enumerate(ms[2]) if not m],
        'multiplicities': {str(k): {','.join(map(str,p)): m for p,m in zip(ps,ms[k])} for k in ms},
    }


def main():
    examples = [inspect(n, lam) for n,lam in
                [(3,(2,1)), (4,(3,1)), (6,(3,2,1)), (9,(5,1,1,1,1)),
                 (9,(3,3,3)), (9,(4,3,1,1)), (10,(4,3,2,1)), (15,(5,4,3,2,1))]]
    exceptions = []
    for n in (2,4,9):
        ps, sizes, chars, dims = table(n)
        self_conjugates = [p for p in ps if conjugate(p) == p]
        missing = {','.join(map(str,p)): [q for q,m in zip(ps,multiplicities(n,p,2)) if not m]
                   for p in self_conjugates}
        assert all(missing.values())
        exceptions.append({'n':n, 'self_conjugate_squares_missing':missing})
    m4 = examples[1]['multiplicities']['3']
    ps4, _, _, ds4 = table(4)
    assert all(m4[','.join(map(str,p))] == d + int(p==(3,1)) for p,d in zip(ps4,ds4))
    ps9, sizes9, chars9, dims9 = table(9)
    h = chars9[ps9.index((5,1,1,1,1))]
    r = chars9[ps9.index((3,3,3))]
    v = chars9[ps9.index((4,3,1,1))]
    zero_terms = [{'cycle_type':p,'class_size':s,'hook_character':x,
                   'rectangle_character':y,'term':s*x*x*y}
                  for p,s,x,y in zip(ps9,sizes9,h,r) if s*x*x*y]
    cube_terms = [{'cycle_type':p,'class_size':s,'character':x,
                   'absolute_cubic_term':s*abs(x)**3}
                  for p,s,x in zip(ps9[:-1],sizes9[:-1],v[:-1]) if x]
    assert sum(t['term'] for t in zero_terms) == 0
    assert sum(t['absolute_cubic_term'] for t in cube_terms) == 833760
    assert 216**3 - 833760 > factorial(9)
    report = {
        'method': 'Exact Murnaghan--Nakayama; all examined character tables checked by row orthogonality and hook dimensions.',
        'scope': 'Finite checks only; not a proof of universal square theorem or large-n asymptotics.',
        'examples':examples, 'exception_checks':exceptions,
        'degree_nine_zero_certificate':zero_terms,
        'degree_nine_cube_certificate':cube_terms,
        'asymptotic_constant_natural_log':log(8)-2,
        'asymptotic_constant_qubits_per_n':(log(8)-2)/log(2),
    }
    dest = Path(__file__).resolve().parents[1] / 'data' / 'quantum_query_checks.json'
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(json.dumps(report,indent=2)+'\n')
    print('All character orthogonality, dimension, multiplicity and resource checks passed.')
    for e in examples:
        f=e['frontier']
        print('n=%s lambda=%s d=%s P1=%s A2=%s A3=%s A4=%s' %
              (e['n'],e['partition'],e['dimension'],e['one_query_unlimited'],
               f[2]['minimum_exact_ancilla'],f[3]['minimum_exact_ancilla'],f[4]['minimum_exact_ancilla']))
    print('Saved',dest)


if __name__ == '__main__':
    main()
