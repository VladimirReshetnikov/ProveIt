"""Independent exact verifier for cumulative restricted-Fock crossings.

The mode action is expanded directly into normal-ordered monomials.
It does not import or call the other verifier's recursive mode construction.
Every field operation is integer arithmetic modulo a specified prime.
"""
from collections import Counter
from functools import lru_cache
from math import comb, factorial
from pathlib import Path
import json


@lru_cache(None)
def partitions(n, minimum=1):
    if n == 0:
        return ((),)
    return tuple((j,) + rest for j in range(minimum, n + 1)
                 for rest in partitions(n - j, j))


def allowed(mu, p):
    return all(j % p for j in mu) and all(m < p for m in Counter(mu).values())


@lru_cache(None)
def level(n, p):
    return tuple(mu for mu in partitions(n) if allowed(mu, p)) if n >= 0 else ()


@lru_cache(None)
def cumulative(n, p):
    return tuple(mu for e in range(max(-1, n) + 1) for mu in level(e, p))


def choose_integer(n, k):
    if k < 0:
        return 0
    if n >= 0:
        return comb(n, k) if k <= n else 0
    return (-1) ** k * comb(k - n - 1, k)


def accum(out, key, value, p):
    value = (out.get(key, 0) + value) % p
    if value:
        out[key] = value
    elif key in out:
        del out[key]


@lru_cache(None)
def mode_expansion(mu, shift, beta, p):
    """Directly expand the normally ordered product in equation (47).

    A DP state stores created variables separately from the still-undifferentiated
    original input. Thus an annihilator can never differentiate a newly created
    variable. The two strings are merged only after all operator factors.
    """
    target = sum(beta) + shift
    if target < 0:
        return ()
    states = {((), beta): 1}
    for part in mu:
        following = {}
        for (created, residual), coefficient in states.items():
            # Creation contributes binom(l-1,part-1) t_l.
            remaining_energy = target - sum(created)
            for j in range(part, remaining_energy + 1):
                if j % p == 0 or created.count(j) >= p - 1:
                    continue
                factor = choose_integer(j - 1, part - 1) % p
                if factor:
                    next_created = tuple(sorted(created + (j,)))
                    accum(following, (next_created, residual), coefficient * factor, p)
            # All derivatives act on the original input, in any order.
            for j, multiplicity in Counter(residual).items():
                factor = choose_integer(-j - 1, part - 1) * j * multiplicity
                if factor % p:
                    reduced = list(residual)
                    reduced.remove(j)
                    accum(following, (created, tuple(reduced)), coefficient * factor, p)
        states = following
    output = {}
    for (created, residual), coefficient in states.items():
        result = tuple(sorted(created + residual))
        if sum(result) == target and allowed(result, p):
            accum(output, result, coefficient, p)
    return tuple(sorted(output.items()))


@lru_cache(None)
def dual_label(mu, p):
    out = {(): 1}
    for n in mu:
        new = {}
        for state, coefficient in out.items():
            for j in range(1, n + 1):
                accum(new, tuple(sorted(state + (j,))),
                      coefficient * (-1) ** (n - 1) * comb(n, j), p)
        out = new
    return tuple(sorted(out.items()))


def z_part(mu):
    return product_integer(j ** multiplicity * factorial(multiplicity)
                           for j, multiplicity in Counter(mu).items())


def product_integer(xs):
    result = 1
    for x in xs:
        result *= x
    return result


def apply_label(label, shift, polynomial, p):
    out = {}
    for mu, c in label:
        if not c % p:
            continue
        for beta, d in polynomial.items():
            for alpha, e in mode_expansion(mu, shift, beta, p):
                accum(out, alpha, c * d * e, p)
    return out


def q_piece(mu, nu, beta, s, p, reverse=False):
    h = sum(mu)
    if sum(nu) != h:
        return {}
    a = dual_label(mu, p)
    b = ((nu, pow(z_part(nu) % p, -1, p)),)
    result = {}
    for i in range(2 * h + 1):
        ai = tuple((tau, c * comb(sum(tau) + h, i) % p)
                   for tau, c in a if i <= sum(tau) + h)
        shift = s - h + i
        if reverse:
            middle = apply_label(ai, shift, {beta: 1}, p)
            out = apply_label(b, -shift, middle, p)
        else:
            middle = apply_label(b, -shift, {beta: 1}, p)
            out = apply_label(ai, shift, middle, p)
        for alpha, c in out.items():
            accum(result, alpha, (-1) ** i * c, p)
    return result


def matrix_rank(matrix, p):
    """Column-oriented exact Gaussian elimination, independent of source verifier."""
    if not matrix:
        return 0
    basis = {}
    for vector in zip(*matrix):
        v = [x % p for x in vector]
        for pivot in sorted(basis):
            multiplier = v[pivot]
            if multiplier:
                v = [(x - multiplier * y) % p for x, y in zip(v, basis[pivot])]
        pivot = next((j for j, x in enumerate(v) if x), None)
        if pivot is not None:
            inverse = pow(v[pivot], -1, p)
            basis[pivot] = [x * inverse % p for x in v]
    return len(basis)


def verify(p, H, E):
    X = tuple(mu for mu in cumulative(H, p) if mu)
    Y = cumulative(E, p)
    sx, sy = len(X), len(Y)
    assert () in Y
    tensors = {s: {} for s in range(-E-H-1, E+H+2)}
    for x, mu in enumerate(X):
        for v, nu in enumerate(X):
            for y, beta in enumerate(Y):
                total = {}
                for s in tensors:
                    q = q_piece(mu, nu, beta, s, p)
                    reverse = q_piece(mu, nu, beta, s, p, True)
                    assert q == reverse, ('locality', p, H, E, mu, nu, beta, s)
                    assert all(sum(alpha) == sum(beta) for alpha in q), 'grade preservation'
                    if abs(s) > E + H:
                        assert not q, 'support'
                    for alpha, c in q.items():
                        assert alpha in Y
                        u = Y.index(alpha)
                        tensors[s][x, y, u, v] = c
                        accum(total, alpha, c, p)
                expected = {beta: 1} if x == v else {}
                assert total == expected, ('crossing', p, H, E, mu, nu, beta, total)
    rowcols = []
    prefactor = H * (H + 2)
    for s in range(-E-H, E+H+1):
        T = tensors[s]
        row = [[T.get((x, y, u, v), 0) for u in range(sy) for v in range(sx)]
               for x in range(sx) for y in range(sy)]
        col = [[T.get((x, y, u, v), 0) for y in range(sy) for v in range(sx)]
               for x in range(sx) for u in range(sy)]
        rr, cc = matrix_rank(row, p), matrix_rank(col, p)
        rb = prefactor * len(cumulative(E + H + s, p))
        cb = prefactor * len(cumulative(E + H - s, p))
        assert rr <= rb and cc <= cb, ('rank_bound', s, rr, cc, rb, cb)
        rowcols.append(dict(s=s, row_rank=rr, column_rank=cc,
                            row_bound=rb, column_bound=cb))
    return dict(characteristic=p, H=H, E=E, label_count=sx, action_count=sy,
                label_weights=sorted({sum(mu) for mu in X}), vacuum_in_action=True,
                exact_crossing=True, locality=True, support=True,
                simultaneous_rank_bounds=True, pieces=rowcols)


if __name__ == '__main__':
    cases = [(2, 5, 4), (2, 8, 4), (3, 3, 3), (5, 2, 4)]
    results = []
    for case in cases:
        result = verify(*case)
        results.append(result)
        print(json.dumps({k: v for k, v in result.items() if k != 'pieces'}), flush=True)
    target = Path(__file__).resolve().parents[1] / 'verification' / 'direct_results.json'
    target.parent.mkdir(exist_ok=True)
    target.write_text(json.dumps(dict(method='direct normal-ordered expansion modulo p',
                                     cases=results), indent=2) + '\n')
