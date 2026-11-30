"""Exact finite scale selection and rational interpolation checks.

For a bounded interval this scores integer x by the sparse exponent vector
of exp(h*D*(R(x)+c)), where h=phi(Q) and D=lcm(1,...,2N). Constants c
cancel in all comparisons. The small fixtures compare integer products.
A larger, inflated-level fixture certifies every adjacent comparison at once.
Python 3.10+; no third-party dependencies.
"""

from fractions import Fraction
from functools import reduce
from math import gcd, isqrt, lcm, prod


def factor(n):
    factors = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            n //= p
            factors[p] = factors.get(p, 0) + 1
        p = 3 if p == 2 else p + 2
    if n > 1:
        factors[n] = 1
    return factors


def phi(q):
    h = q
    for p in factor(q):
        h = h // p * (p - 1)
    return h


def events(q, d, limit):
    """List (a, prime base, 1-Legendre(a,d)), retaining zero weights."""
    assert q >= 1 and d > 2 and d % 2 and factor(d) == {d: 1}
    answer = []
    for a in range(1 + q, limit + 1, q):
        factors = factor(a)
        if len(factors) == 1:
            symbol = pow(a % d, (d - 1) // 2, d)
            if symbol == d - 1:
                symbol = -1
            assert symbol in (-1, 0, 1)
            answer.append((a, next(iter(factors)), 1 - symbol))
    return answer


def score(x, h, D, ev):
    z = {p: -D * j for p, j in factor(x).items()}
    for a, p, w in ev:
        if a <= x:
            z[p] = z.get(p, 0) + h * w * (D // a - D // x)
    return {p: j for p, j in z.items() if j}


def ratio(left, right):
    """Return numerator, denominator and their common positive exponent.

    The unreduced score ratio equals (numerator/denominator)**exponent.
    """
    exponents = {p: left.get(p, 0) - right.get(p, 0) for p in left.keys() | right.keys()}
    unit = reduce(gcd, (abs(j) for j in exponents.values()), 0) or 1
    numerator = prod(p**(j // unit) for p, j in exponents.items() if j > 0)
    denominator = prod(p**(-j // unit) for p, j in exponents.items() if j < 0)
    return numerator, denominator, unit


def compare(s1, s2):
    num, den, _ = ratio(s1, s2)
    return (num > den) - (num < den)


def first_max(items):
    """Smallest maximizing index in ascending order, even on exact ties."""
    it = iter(items)
    result = next(it)
    for candidate in it:
        if compare(candidate[1], result[1]) > 0:
            result = candidate
    return result


def neighbor(x, h, D, ev):
    """Independent sparse score ratio for R(x+1)-R(x).

    The new event at x+1 has initial contribution zero.
    """
    v = {p: D * j for p, j in factor(x).items()}
    for p, j in factor(x + 1).items():
        v[p] = v.get(p, 0) - D * j
    assert D % (x * (x + 1)) == 0
    step = D // (x * (x + 1))
    for a, p, w in ev:
        if a <= x:
            v[p] = v.get(p, 0) + h * step * w
    return {p: j for p, j in v.items() if j}


def jump_free_candidates(N, h, D, ev):
    """One maximizing point for each positive-event-free set of edges.

    If S=sum(w log p) is fixed on edges j, the sign of each increase is
    the sign of h*S-j*(j+1)*log(1+1/j). The last expression subtracted
    belongs to (j,j+1), hence increases strictly with j.
    """
    boundaries = [N] + [a for a, _, w in ev if w and N < a < 2*N] + [2*N]
    for a, b in zip(boundaries, boundaries[1:]):
        left, right = a, b
        while left < right:
            j = (left + right) // 2
            if compare(neighbor(j, h, D, ev), {}) <= 0:
                right = j
            else:
                left = j + 1
        yield left, score(left, h, D, ev)


def small(q, d, N, winner):
    D = lcm(*range(1, 2 * N + 1))
    h = phi(q)
    ev = events(q, d, 2 * N)
    scores = {x: score(x, h, D, ev) for x in range(N, 2 * N + 1)}
    x, best = first_max(scores.items())
    assert x == winner and all(compare(best, v) >= 0 for v in scores.values())
    assert first_max(jump_free_candidates(N, h, D, ev)) == (x, best)
    for k in range(N, 2 * N):
        step = neighbor(k, h, D, ev)
        assert ratio(scores[k + 1], scores[k]) == ratio(step, {})
    if N < x < 2 * N:
        left, right = (neighbor(j, h, D, ev) for j in (x - 1, x))
        assert compare(left, {}) > 0 and compare(right, {}) < 0
        a, b, c = ratio(left, {})
        e, f, g = ratio(right, {})
        print(f"Q={q}, d={d}, [{N},{2*N}]: unique interior maximum {x}; "
              f"adjacent ratios ({a}/{b})^{c} > 1 and ({e}/{f})^{g} < 1")
        assert all(compare(best, v) > 0 for k, v in scores.items() if k != x)
    else:
        print(f"Q={q}, d={d}, [{N},{2*N}]: first maximum {x}")
    return ev


def log_interval(z, terms=14):
    """Certified log(z) endpoints for 1<=z<=2 via the atanh series."""
    assert 1 <= z <= 2
    t = (z - 1) / (z + 1)
    lower = 2 * sum(t**(2*k+1) / (2*k+1) for k in range(terms))
    upper = lower + 2 * t**(2*terms+1) / ((2*terms+1) * (1-t*t))
    return lower, upper


def interpolation_checks():
    count = 0
    for x in (4, 7, 12):
        lo, hi = Fraction(1, x+1), Fraction(1, x)
        for h in (1, 3, 7):
            for j in range(1, 10):
                t = Fraction(j, 10)
                u = (1-t)*lo + t*hi
                # The second derivative of log on this interval is >= -1/lo^2.
                log_u_lo, log_u_hi = log_interval(u/lo)
                log_hi_lo, log_hi_hi = log_interval(hi/lo)
                gap_lo = (log_u_lo - t * log_hi_hi) / h
                gap_hi = (log_u_hi - t * log_hi_lo) / h
                bound = t*(1-t)*(hi-lo)**2/(2*h*lo**2)
                assert 0 <= gap_lo <= gap_hi <= bound
                # Probe all hinge branches, including a crossing inside this panel.
                for at in (lo, hi, (lo+hi)/2, hi + (hi-lo), lo - (hi-lo)):
                    hinge = lambda s: max(Fraction(0), at-s)
                    assert hinge(u) <= (1-t)*hinge(lo) + t*hinge(hi)
                count += 1
    print(f"{count} reciprocal interpolation panels passed with certified rational log enclosures")


def main():
    ev = small(1, 5, 3, 4)
    assert {w for _, _, w in ev} == {0, 1, 2}
    small(1, 3, 5, 6)
    small(1, 53, 4, 7)
    small(18480, 9239, 4, 4)
    # Exercise a genuine equal-score comparison, using two differently presented
    # vectors for the same rational number. The artificial fixture tests ties.
    assert first_max([(7, {2: 1}), (8, {2: 1, 3: 0}), (9, {})])[0] == 7

    Q, d, N = 18480, 9239, 260000
    assert d % Q == Q // 2 - 1
    h = phi(Q)
    ev = events(Q, d, 2*N)
    positive = [(a, p, w) for a, p, w in ev if w]
    assert positive == [(258721, 258721, 2)]
    # S(j)=sum w*log(p). Since log p <= bit_length(p), prove h*S(j)<j on
    # the entire panel. log(1+1/j)>=1/(j+1) then proves strict decrease.
    bound = h * sum(w * p.bit_length() for a, p, w in positive)
    assert bound < N
    print(f"Q={Q}, d={d}, [{N},{2*N}]: h={h}; sole positive event {positive}; "
          f"h*S(j)<={bound}<{N}; unique maximum {N}")
    # A genuine dyadic block at an inflated level with an interior maximizer.
    # The comparison uses certified logarithm intervals, avoiding exponentiation
    # to a multiple of lcm(1,...,131072).
    d, N, x = 619079, 2**16, 83889
    assert d % Q == Q // 2 - 1
    active = [v for v in events(Q, d, 2*N) if v[2]]
    assert active == [(55441, 55441, 2)] and 55441 < N
    p = active[0][1]
    b = p.bit_length() - 1
    log2_lower, log2_upper = log_interval(Fraction(2))
    logm_lower, logm_upper = log_interval(Fraction(p, 2**b))
    slope_lo = 2*h*(b*log2_lower + logm_lower)
    slope_hi = 2*h*(b*log2_upper + logm_upper)
    assert Fraction(838892134,10000) < slope_lo <= slope_hi < Fraction(838892135,10000)
    for k in (x-1, x):
        ll, lu = log_interval(Fraction(k+1, k))
        assert k + Fraction(4999,10000) < k*(k+1)*ll <= k*(k+1)*lu < k + Fraction(1,2)
    # There is no jump on the block. f(k) is strictly increasing, so these
    # adjacent strict inequalities prove a global strict maximum.
    print(f"Q={Q}, d={d}, [{N},{2*N}]: h*S lies in (83889.2134,83889.2135); "
          f"unique interior maximum {x}")
    interpolation_checks()


if __name__ == "__main__":
    main()
