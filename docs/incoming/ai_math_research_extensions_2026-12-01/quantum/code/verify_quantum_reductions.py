#!/usr/bin/env python3
"""Exact, small-instance checks for the quantum lower-bound manuscript.

This is not an implementation of the accepted subexponential #SAT algorithm.
Two independent evaluators are compared: a Q(zeta_8) state vector and a
Feynman-path phase counter. All comparisons are exact; no floating point is used.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import argparse
import json
import random


def scalar(x=0):
    return (F(x), F(0), F(0), F(0))


ZERO, ONE = scalar(), scalar(1)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def neg(a):
    return tuple(-x for x in a)


def sub(a, b):
    return add(a, neg(b))


def scale(a, t):
    return tuple(x * t for x in a)


def mul(a, b):
    c = [F(0)] * 4
    for i in range(4):
        for j in range(4):
            k = i + j
            c[k % 4] += (-1 if k >= 4 else 1) * a[i] * b[j]
    return tuple(c)


def zeta_power(k):
    k %= 8
    a = [F(0)] * 4
    a[k % 4] = F(-1 if k >= 4 else 1)
    return tuple(a)


ZETA = zeta_power(1)
INV_SQRT2 = scale(sub(zeta_power(1), zeta_power(3)), F(1, 2))


def conjugate(a):
    ans = ZERO
    for i, x in enumerate(a):
        ans = add(ans, scale(zeta_power(-i), x))
    return ans


def real_sign(a):
    # A real element is a0 + a1*(zeta-zeta^3) = a0 + a1*sqrt(2).
    assert a[2] == 0 and a[3] == -a[1], a
    x, y = a[0], a[1]
    if not y:
        return (x > 0) - (x < 0)
    if not x:
        return (y > 0) - (y < 0)
    if (x > 0) == (y > 0):
        return 1 if x > 0 else -1
    d = x * x - 2 * y * y
    return ((d > 0) - (d < 0)) * (1 if x > 0 else -1)


def bit(x, q):
    return (x >> q) & 1


def classical_gate(state, gate):
    op, *w = gate
    if op == "X":
        return state ^ (1 << w[0])
    if op == "CX":
        return state ^ ((1 << w[1]) if bit(state, w[0]) else 0)
    if op == "CCX":
        return state ^ ((1 << w[2]) if bit(state, w[0]) and bit(state, w[1]) else 0)
    raise ValueError(gate)


def state_vector(gates, initial=0):
    """Independent exact algebraic state-vector evaluator."""
    vec = {initial: ONE}
    for gate in gates:
        op, *w = gate
        nxt = defaultdict(lambda: ZERO)
        for state, amp in vec.items():
            if op == "H":
                q = w[0]
                base = state & ~(1 << q)
                v = mul(amp, INV_SQRT2)
                nxt[base] = add(nxt[base], v)
                v1 = neg(v) if bit(state, q) else v
                nxt[base | (1 << q)] = add(nxt[base | (1 << q)], v1)
            elif op == "T":
                nxt[state] = add(nxt[state], mul(amp, ZETA) if bit(state, w[0]) else amp)
            else:
                dst = classical_gate(state, gate)
                nxt[dst] = add(nxt[dst], amp)
        vec = {s: a for s, a in nxt.items() if a != ZERO}
    return vec


def direct_probability(gates, output, initial=0):
    ans = ZERO
    for state, amp in state_vector(gates, initial).items():
        if bit(state, output):
            ans = add(ans, mul(amp, conjugate(amp)))
    return ans


def phase_paths(gates, initial=0):
    """Integer-only path representation; multiplicities retained."""
    paths = Counter({(initial, 0): 1})
    h = 0
    for gate in gates:
        op, *w = gate
        nxt = Counter()
        for (state, phase), count in paths.items():
            if op == "H":
                q = w[0]
                u = bit(state, q)
                for v in (0, 1):
                    dst = (state & ~(1 << q)) | (v << q)
                    nxt[(dst, (phase + 4 * u * v) % 8)] += count
            elif op == "T":
                nxt[(state, (phase + bit(state, w[0])) % 8)] += count
            else:
                nxt[(classical_gate(state, gate), phase)] += count
        if op == "H":
            h += 1
        paths = nxt
    assert sum(paths.values()) == 2 ** h
    return h, paths


def path_pair_probability(gates, output, initial=0):
    h, paths = phase_paths(gates, initial)
    groups = defaultdict(Counter)
    for (state, phase), count in paths.items():
        if bit(state, output):
            groups[state][phase] += count
    counts = [0] * 8
    for phases in groups.values():
        for a, na in phases.items():
            for b, nb in phases.items():
                counts[(a - b) % 8] += na * nb
    prob = ZERO
    for r, nr in enumerate(counts):
        prob = add(prob, scale(zeta_power(r), F(nr, 2 ** h)))
    assert (prob == ZERO) == all(counts[j] == counts[j + 4] for j in range(4))
    return prob, counts, h


def verify_probability(gates, output, initial=0):
    direct = direct_probability(gates, output, initial)
    via_paths, counts, h = path_pair_probability(gates, output, initial)
    assert direct == via_paths, (gates, initial, direct, via_paths)
    assert real_sign(direct) >= 0 and real_sign(sub(ONE, direct)) >= 0
    return direct, counts, h


def remap(gates, offset):
    return [(g[0], *(q + offset for q in g[1:])) for g in gates]


def lookup_circuit(values):
    """Two address bits on wires 0,1; output wire 2, initially zero."""
    assert len(values) == 4
    gates = []
    for j, value in enumerate(values):
        if not value:
            continue
        flips = [q for q in range(2) if not bit(j, q)]
        gates += [("X", q) for q in flips]
        gates.append(("CCX", 0, 1, 2))
        gates += [("X", q) for q in reversed(flips)]
    return gates


def disagreement_circuit(qgates, qwidth):
    # Reference address is retained on wires 0,1.
    gates = [("H", 0), ("H", 1)]
    offsets = [2, 2 + qwidth]
    for offset in offsets:
        gates += [("CX", j, offset + j) for j in range(2)]
        gates += remap(qgates, offset)
    out = 2 + 2 * qwidth
    gates += [("CX", offset + 2, out) for offset in offsets]
    return gates, out


def clause_circuit(qgates, qwidth, all_eight=False):
    """Query variables 0,1,2, using fresh Q copies.

    With all_eight=True, the clause sign pattern is a uniform retained 3-bit
    reference: all eight possible 3-clauses, an unsatisfiable formula.
    Otherwise check the one positive clause x0 OR x1 OR x2.
    """
    ref = 3 if all_eight else 0
    gates = [("H", j) for j in range(ref)]
    outs = []
    for variable in range(3):
        offset = ref + variable * qwidth
        gates += [("X", offset + j) for j in range(2) if bit(variable, j)]
        gates += remap(qgates, offset)
        out = offset + 2
        if all_eight:
            gates.append(("CX", variable, out))
        else:
            gates.append(("X", out))
        outs.append(out)
    scratch = ref + 3 * qwidth
    flag = scratch + 1
    gates += [("CCX", outs[0], outs[1], scratch), ("CCX", scratch, outs[2], flag)]
    return gates, flag


def clause_holds(clause, assignment):
    return any(assignment[j] == wanted for j, wanted in clause)


def violation_probability(clauses, probabilities):
    total = ZERO
    for clause in clauses:
        p = ONE
        for j, wanted in clause:
            p = mul(p, sub(ONE, probabilities[j]) if wanted else probabilities[j])
        total = add(total, p)
    return scale(total, F(1, len(clauses)))


def encode_ring(a):
    return [str(x) for x in a]


def run(seed, random_cases):
    rng = random.Random(seed)
    checks = Counter()
    samples = []
    # Hand-selected destructive/constructive interference and irrational examples.
    fixed = [[], [("H", 0)], [("H", 0), ("H", 0)],
             [("H", 0), ("T", 0), ("H", 0)],
             [("H", 0), ("CX", 0, 1)],
             [("X", 0), ("X", 1), ("CCX", 0, 1, 2)]]
    for gates in fixed:
        for output in range(3):
            verify_probability(gates, output)
            checks["fixed_probability_identities"] += 1
    for _ in range(random_cases):
        width = rng.randint(2, 4)
        gates = []
        for _ in range(rng.randint(1, 14)):
            op = rng.choice(["H", "T", "X", "CX", "CCX"])
            if op == "CCX" and width < 3:
                op = "CX"
            arity = {"H": 1, "T": 1, "X": 1, "CX": 2, "CCX": 3}[op]
            gates.append((op, *rng.sample(range(width), arity)))
        initial = rng.randrange(2 ** width)
        verify_probability(gates, rng.randrange(width), initial)
        checks["random_probability_identities"] += 1
    q_examples = [
        ("zero", [], 3),
        ("exact_lookup", lookup_circuit([1, 0, 1, 0]), 3),
        ("exact_with_garbage", lookup_circuit([1, 0, 1, 0]) + [("CX", 2, 3), ("H", 3)], 4),
        ("fair_coin", [("H", 2)], 3),
        ("irrational_bias", [("H", 2), ("T", 2), ("H", 2)], 3),
        ("noisy_lookup", lookup_circuit([1, 0, 1, 0]) + [("H", 2), ("T", 2), ("H", 2)], 3),
    ]
    for name, qgates, qwidth in q_examples:
        probs = [verify_probability(qgates, 2, j)[0] for j in range(4)]
        checks["basis_input_probabilities"] += 4
        dgates, dout = disagreement_circuit(qgates, qwidth)
        actual_delta, _, _ = verify_probability(dgates, dout)
        expected_delta = ZERO
        for p in probs:
            expected_delta = add(expected_delta, scale(mul(p, sub(ONE, p)), F(1, 2)))
        assert actual_delta == expected_delta
        assert (actual_delta == ZERO) == all(p in (ZERO, ONE) for p in probs)
        checks["coherent_disagreement_tests"] += 1
        sat_gates, sat_out = clause_circuit(qgates, qwidth)
        sat_v, _, _ = verify_probability(sat_gates, sat_out)
        expected_v = ONE
        for p in probs[:3]:
            expected_v = mul(expected_v, sub(ONE, p))
        assert sat_v == expected_v
        checks["coherent_single_clause_tests"] += 1
        unsat_gates, unsat_out = clause_circuit(qgates, qwidth, all_eight=True)
        unsat_v, _, _ = verify_probability(unsat_gates, unsat_out)
        assert unsat_v == scalar(F(1, 8))
        assert real_sign(sub(unsat_v, scalar(F(1, 64)))) >= 0
        checks["coherent_unsat_gap_tests"] += 1
        for trial in range(30):
            r = rng.choice([2, 4, 8])
            clauses = [[(rng.randrange(4), rng.randrange(2)) for _ in range(rng.randint(1, 3))]
                       for _ in range(r)]
            if trial < 10:
                clauses[:2] = [[(0, 0)], [(0, 1)]]
            assignments = list(product((0, 1), repeat=4))
            satisfying = [a for a in assignments if all(clause_holds(c, a) for c in clauses)]
            v = violation_probability(clauses, probs)
            b = max(map(len, clauses))
            if not satisfying:
                lower = scalar(F(1, r * 2 ** b))
                assert real_sign(sub(v, lower)) >= 0
                rounded = tuple(int(real_sign(sub(p, scalar(F(1, 2)))) >= 0) for p in probs)
                assert not all(clause_holds(c, rounded) for c in clauses)
                checks["unsat_rounding_gap_instances"] += 1
            else:
                a = satisfying[0]
                errors = [sub(ONE, p) if wanted else p for p, wanted in zip(probs, a)]
                worst = errors[0]
                for error in errors[1:]:
                    if real_sign(sub(error, worst)) > 0:
                        worst = error
                assert all(real_sign(sub(worst, e)) >= 0 for e in errors)
                assert real_sign(sub(scale(worst, b), v)) >= 0
                checks["satisfiable_union_bound_instances"] += 1
        samples.append({"name": name, "p_j_power_basis": [encode_ring(p) for p in probs],
                        "delta_power_basis": encode_ring(actual_delta),
                        "single_clause_violation_power_basis": encode_ring(sat_v),
                        "eight_clause_violation_power_basis": encode_ring(unsat_v)})
    return {"status": "PASS", "seed": seed, "random_cases": random_cases,
            "checks": dict(checks), "total_checks": sum(checks.values()),
            "arithmetic": "Exact rational coefficients in Q[zeta]/(zeta^4+1)",
            "scope": "Finite reduction identities only; not the #SAT engine or the asymptotic lower bound",
            "examples": samples}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=20261201)
    parser.add_argument("--random-cases", type=int, default=120)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = run(args.seed, args.random_cases)
    payload = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(payload)
    print(json.dumps({k: result[k] for k in ("status", "checks", "total_checks", "scope")}, indent=2))


if __name__ == "__main__":
    main()
