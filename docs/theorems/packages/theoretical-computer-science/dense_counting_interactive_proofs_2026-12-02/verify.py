#!/usr/bin/env python3
"""Exact finite tests for the reductions. Uses exhaustive/DPLL counting, not AF-E01."""
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from math import prod, isqrt
import json
import random
from pathlib import Path


@dataclass
class Factor:
    scope: tuple
    table: dict
    hard: bool

    def at(self, values):
        return self.table[tuple(values[i] for i in self.scope)]


def tuples(q, n):
    return product(range(q), repeat=n)


def factor(scope, q, fn, hard=True):
    scope = tuple(scope)
    return Factor(scope, {u: int(fn(u)) for u in tuples(q, len(scope))}, hard)


def direct_count(n, q, factors):
    return sum(prod(f.at(x) for f in factors) for x in tuples(q, n))


def bits(x, k):
    return tuple((x >> j) & 1 for j in range(k))


def from_bits(b):
    return sum(v << j for j, v in enumerate(b))


def dpll_count(n, clauses):
    """Tiny exact reference counter; accounts for absent declared bits."""
    clauses = tuple(tuple(c) for c in clauses)
    def assign(cs, var, val):
        good = var if val else -var
        return tuple(tuple(l for l in c if l != -good) for c in cs if good not in c)
    def rec(cs, remaining):
        if not cs:
            return 1 << len(remaining)
        if any(not c for c in cs):
            return 0
        unit = next((c[0] for c in cs if len(c) == 1), None)
        if unit is not None:
            v = abs(unit)
            return rec(assign(cs, v, unit > 0), remaining - {v})
        v = abs(min(cs, key=len)[0])
        return sum(rec(assign(cs, v, b), remaining - {v}) for b in (0, 1))
    return rec(clauses, frozenset(range(1, n + 1)))


class CNF:
    def __init__(self):
        self.n = 0
        self.clauses = []
    def fresh(self, k=1):
        out = tuple(range(self.n + 1, self.n + k + 1))
        self.n += k
        return out
    def forbid(self, ids, values):
        self.clauses.append(tuple(-i if b else i for i, b in zip(ids, values)))
    def truth_output(self, inputs, fn):
        """Wire 0 is constant zero. Enforce exactly one output bit."""
        y, = self.fresh()
        scope = tuple(dict.fromkeys(i for i in inputs if i))
        for u in tuples(2, len(scope)):
            d = dict(zip(scope, u))
            want = int(fn(tuple(d.get(i, 0) for i in inputs)))
            self.forbid(scope + (y,), u + (1 - want,))
        return y
    def add(self, xs, ys):
        k = max(len(xs), len(ys))
        xs = xs + (0,) * (k - len(xs))
        ys = ys + (0,) * (k - len(ys))
        carry = 0
        out = []
        for x, y in zip(xs, ys):
            ins = (x, y, carry)
            out.append(self.truth_output(ins, lambda u: sum(u) % 2))
            carry = self.truth_output(ins, lambda u: sum(u) >= 2)
        return tuple(out) + (carry,)


def histogram_compile(n, q, factors, modulus):
    """Paper's finite-alphabet digit-index compiler, actual Boolean CNF output."""
    a = (q - 1).bit_length()
    ell = (modulus - 1).bit_length()
    b = max(1, (ell - 1).bit_length())
    group_size = max(1, b // a)
    cnf = CNF()
    sites = [cnf.fresh(a) for _ in range(n)]
    for wires in sites:
        for u in range(q, 1 << a):
            cnf.forbid(wires, bits(u, a))
    soft = []
    for f in factors:
        if not f.hard:
            soft.append(f)
            continue
        wires = tuple(v for i in f.scope for v in sites[i])
        for u, val in f.table.items():
            if not val:
                cnf.forbid(wires, tuple(j for x in u for j in bits(x, a)))
    indices = []
    for start in range(0, len(soft), group_size):
        group = soft[start:start + group_size]
        scope = tuple(sorted(set(i for f in group for i in f.scope)))
        wires = tuple(v for i in scope for v in sites[i])
        idx = cnf.fresh(b)
        indices.append(idx)
        for u in tuples(q, len(scope)):
            d = dict(zip(scope, u))
            value = prod(f.at(d) for f in group) % modulus
            prefix = tuple(j for x in u for j in bits(x, a))
            for digit in range(1 << b):
                if digit >= ell or not (value >> digit) & 1:
                    cnf.forbid(wires + idx, prefix + bits(digit, b))
    j = len(indices)
    if j == 0:
        return cnf, (), 0
    level = indices
    while len(level) > 1:
        level = [cnf.add(level[i], level[i + 1]) if i + 1 < len(level)
                 else level[i] for i in range(0, len(level), 2)]
    return cnf, level[0], j * (ell - 1)


def modular_count(n, q, factors, p):
    cnf, output, max_e = histogram_compile(n, q, factors, p)
    if not output:
        return dpll_count(cnf.n, cnf.clauses) % p
    total = 0
    for e in range(max_e + 1):
        pins = [(i if b else -i,) for i, b in zip(output, bits(e, len(output)))]
        total += pow(2, e, p) * dpll_count(cnf.n, cnf.clauses + pins)
    return total % p


@lru_cache(maxsize=None)
def lagrange(q, p, x):
    if 0 <= x < q:
        return tuple(int(u == x) for u in range(q))
    return tuple(prod((x - d) * pow((c - d) % p, -1, p)
                      for d in range(q) if d != c) % p for c in range(q))


def extension(f, values, q, p):
    lam = [lagrange(q, p, values[i] % p) for i in f.scope]
    return sum(v * prod(l[u] for l, u in zip(lam, key))
               for key, v in f.table.items()) % p


def residual(n, q, p, factors, prefix):
    """Prefix is dict of original-site indices -> field values."""
    remaining = tuple(i for i in range(n) if i not in prefix)
    ren = {i: j for j, i in enumerate(remaining)}
    scalar = 1
    hard, soft = [], []
    crossed = {}
    for f in factors:
        old_scope = tuple(i for i in f.scope if i not in prefix)
        new_scope = tuple(ren[i] for i in old_scope)
        if not old_scope:
            scalar = scalar * extension(f, prefix, q, p) % p
        elif len(old_scope) == len(f.scope) and f.hard:
            hard.append(Factor(new_scope, f.table.copy(), True))
        else:
            table = {u: extension(f, prefix | dict(zip(old_scope, u)), q, p)
                     for u in tuples(q, len(old_scope))}
            if f.hard:
                # canonical order, for scopes that are not initially sorted
                order = tuple(sorted(new_scope))
                table = {tuple(u[new_scope.index(i)] for i in order): v
                         for u, v in table.items()}
                if order not in crossed:
                    crossed[order] = table
                else:
                    crossed[order] = {u: crossed[order][u] * v % p for u, v in table.items()}
            else:
                soft.append(Factor(new_scope, table, False))
    soft += [Factor(scope, table, False) for scope, table in crossed.items()]
    return len(remaining), scalar, hard + soft, len(crossed)


def frontier(factors, prefix):
    P = set(prefix)
    return len({frozenset(f.scope) - P for f in factors if f.hard
                and set(f.scope) & P and set(f.scope) - P})


def direct_partial(n, q, p, factors, prefix):
    rest = [i for i in range(n) if i not in prefix]
    return sum(prod(extension(f, prefix | dict(zip(rest, u)), q, p)
                    for f in factors) for u in tuples(q, len(rest))) % p


def interpolate(points, p):
    """Return coefficients in increasing order."""
    result = [0] * len(points)
    for x, y in points:
        pol = [1]
        denom = 1
        for z, _ in points:
            if z == x:
                continue
            new = [0] * (len(pol) + 1)
            for i, a in enumerate(pol):
                new[i] = (new[i] - z * a) % p
                new[i + 1] = (new[i + 1] + a) % p
            pol = new
            denom = denom * (x - z) % p
        mul = y * pow(denom, -1, p) % p
        result = [(a + mul * b) % p for a, b in zip(result, pol)]
    return result


def evaluate(poly, x, p):
    z = 0
    for c in reversed(poly):
        z = (z * x + c) % p
    return z


def signed_circuit(n, gates, output_pins):
    """Input literals are (wire_index, negated); a gate output is n+i."""
    g = len(gates)
    result = []
    for i, (op, literals) in enumerate(gates):
        y, z = n + i, n + g + i
        for wire, neg in literals:
            # AND uses complement of its input literals, OR uses originals.
            negative = bool(neg) ^ (op == 'AND')
            result.append(factor((z, wire), 2,
                                 lambda u, negative=negative: not u[0] or not (u[1] ^ negative)))
        def weight(u, op=op):
            sel, value = u
            value ^= (op == 'AND')
            return value if sel == 0 else 1 - 2 * value
        result.append(factor((z, y), 2, weight, False))
    for wire, bit in output_pins.items():
        result.append(factor((wire,), 2, lambda u, bit=bit: u[0] == bit))
    return n + 2 * g, result


def circuit_count(n, gates, pins):
    ans = 0
    for primary in tuples(2, n):
        x = list(primary)
        for op, literals in gates:
            values = [x[i] ^ neg for i, neg in literals]
            x.append(int(any(values) if op == 'OR' else all(values)))
        ans += all(x[i] == b for i, b in pins.items())
    return ans


def make_random_factors(rng, n, q, m, arity=3):
    result = []
    for _ in range(m):
        r = rng.randrange(min(n, arity) + 1)
        scope = tuple(rng.sample(range(n), r))
        hard = rng.random() < .65
        table = {u: rng.randrange(2) if hard else rng.randrange(-7, 8)
                 for u in tuples(q, r)}
        result.append(Factor(scope, table, hard))
    return result


def run():
    rng = random.Random(20261202)
    stats = defaultdict(int)
    max_bits = max_width = 0
    # Force no soft factors, invalid alphabet codes, zero weights, empty scopes,
    # absent sites, negative weights and grouping at b > a, in addition to random tests.
    instances = [(2, 3, [], 17),
                 (2, 3, [factor((0, 1), 3, lambda u: u[0] != u[1])], 9),
                 (1, 2, [factor((), 2, lambda u: -7, False),
                          factor((0,), 2, lambda u: 0 if u[0] == 0 else 11, False)], 257),
                 (2, 2, [factor((0,), 2, lambda u: 13 - 9*u[0], False),
                          factor((1,), 2, lambda u: 6 + 5*u[0], False),
                          factor((0, 1), 2, lambda u: u != (1, 1))], 65537)]
    for _ in range(65):
        n, q = rng.randrange(1, 4), rng.randrange(2, 5)
        instances.append((n, q, make_random_factors(rng, n, q, rng.randrange(1, 6), 2),
                          rng.choice((2, 3, 5, 9, 17, 257))))
    for n, q, factors, p in instances:
        got = modular_count(n, q, factors, p)
        assert got == direct_count(n, q, factors) % p, (n, q, p, got)
        cnf, _, _ = histogram_compile(n, q, factors, p)
        max_bits = max(max_bits, cnf.n)
        max_width = max(max_width, max(map(len, cnf.clauses), default=0))
        stats['modular_compiler_instances'] += 1
    # Compare every residual sum with the original polynomial, and check scope bound.
    for _ in range(90):
        n, q, p = rng.randrange(2, 5), rng.randrange(2, 5), 101
        fs = make_random_factors(rng, n, q, rng.randrange(3, 11))
        order = rng.sample(range(n), n)
        prefix = {}
        for i in order:
            prefix[i] = rng.randrange(p)
            k, scalar, residual_fs, count = residual(n, q, p, fs, prefix)
            assert count == frontier(fs, prefix)
            assert sum(not f.hard for f in residual_fs) <= count + sum(not f.hard for f in fs)
            got = scalar * direct_count(k, q, residual_fs) % p
            assert got == direct_partial(n, q, p, fs, prefix)
            stats['residual_prefix_checks'] += 1
            if k <= 2 and stats['residual_compiler_checks'] < 20:
                assert scalar * modular_count(k, q, residual_fs, p) % p == got
                stats['residual_compiler_checks'] += 1
    # End-to-end honest transcripts over an alphabet with non-Boolean challenges.
    for _ in range(28):
        n, q, p = rng.randrange(1, 5), rng.randrange(2, 5), 101
        fs = make_random_factors(rng, n, q, rng.randrange(3, 8), 3)
        order = rng.sample(range(n), n)
        claim = direct_count(n, q, fs) % p
        prefix = {}
        for i in order:
            d = (q - 1) * sum(i in f.scope for f in fs)
            points = []
            for a in range(d + 1):
                k, c, rf, _ = residual(n, q, p, fs, prefix | {i: a})
                points.append((a, c * direct_count(k, q, rf) % p))
            coeffs = interpolate(points, p)
            assert sum(evaluate(coeffs, a, p) for a in range(q)) % p == claim
            r = rng.randrange(64)
            claim = evaluate(coeffs, r, p)
            prefix[i] = r
            assert claim == direct_partial(n, q, p, fs, prefix)
            stats['sumcheck_round_checks'] += 1
        assert claim == prod(extension(f, prefix, q, p) for f in fs) % p
        stats['honest_transcripts'] += 1
    for _ in range(100):
        n, g = rng.randrange(1, 4), rng.randrange(1, 5)
        gates = [(rng.choice(('OR', 'AND')),
                  [(rng.randrange(n + i), rng.randrange(2)) for _ in range(rng.randrange(5))])
                 for i in range(g)]
        pins = {n + g - 1: rng.randrange(2)}
        if rng.random() < .5:
            pins[rng.randrange(n)] = rng.randrange(2)
        k, fs = signed_circuit(n, gates, pins)
        assert direct_count(k, 2, fs) == circuit_count(n, gates, pins)
        stats['signed_circuit_checks'] += 1
    stats['maximum_compiler_variables'] = max_bits
    stats['maximum_compiler_clause_width'] = max_width
    return {'status': 'PASS', 'seed': 20261202, 'checks': dict(stats),
            'scope': 'Finite exact checks of the reductions only; no AF-E01 implementation, timing claim, or formal proof check.'}


if __name__ == '__main__':
    result = run()
    report = json.dumps(result, indent=2) + '\n'
    Path(__file__).with_name('verification.json').write_text(report)
    print(report, end='')
