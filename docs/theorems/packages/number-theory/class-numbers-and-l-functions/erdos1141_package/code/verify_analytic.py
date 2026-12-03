#!/usr/bin/env python3
"""Computer check of the two numerical statements used for n >= N0 = 10^13.

(1) Split-prime inequality (Lemma 2):  for L >= L0 = log(4*N0),
        sqrt(L)/(3 log L) > 1/(2 pi) + 1/log L + (3 log L/(4 pi) + 1/(2 pi) + 4/log L)/L
                             + (L/log 3 + 4)/L^(5/2).
    The left side increases and the right side decreases in L, so one evaluation suffices.

(2) Sieve condition (Lemma 4) for N0 <= n < P_20 = 2*3*5*...*73:
    for every S subset of {3,5,7,11,13,17} and every r >= 0 with
        2 * prod(S) * rho_1...rho_r <= n      (rho_j = j-th prime >= 19),
    and every integer T >= T(n) = floor( sqrt(n - L^3) / (2 L^3) ),  L = log(4n):
        minwin_S(T) - sum_{j<=r} maxwin_S(ceil(T/rho_j)) >= 1,
    where minwin_S(T), maxwin_S(T) are the least and greatest number of integers coprime
    to prod(S) in a window of T consecutive integers.
    For T <= TCAP the window counts are computed exactly; for T > TCAP we use
        minwin >= T*delta - E,  maxwin(m) <= m*delta + E,
    with delta = phi(Q)/Q and E the oscillation of the discrepancy over one period.

(3) Base case of the induction for n >= P_20 (Lemma 5):  tau(P_20) >= 2^19 * 22 + 1.
"""
import math, numpy as np
N0 = 10**13
S0 = [3, 5, 7, 11, 13, 17]
TCAP = 4000
def primes_from(a, k):
    ps, m = [], a
    while len(ps) < k:
        if all(m % d for d in range(2, int(m**0.5) + 1)): ps.append(m)
        m += 1
    return ps
RHO = primes_from(19, 40)
ALLP = primes_from(2, 21)
P20 = math.prod(ALLP)                      # 2*3*...*73
assert ALLP[-1] == 73

# ---------- (1)
L0 = math.log(4 * N0)
lhs = math.sqrt(L0) / (3 * math.log(L0))
rhs = (1/(2*math.pi) + 1/math.log(L0)
       + (3*math.log(L0)/(4*math.pi) + 1/(2*math.pi) + 4/math.log(L0)) / L0
       + (L0/math.log(3) + 4) / L0**2.5)
print("(1) L0 = %.6f   lhs = %.6f   rhs = %.6f   ok = %s" % (L0, lhs, rhs, lhs > rhs))
assert lhs > rhs + 1e-3

# ---------- (2)
def T_of(n):                                # floor with a safety factor against rounding
    X = math.log(4 * n) ** 3
    return int(math.floor(math.sqrt(n - X) / (2 * X) * (1 - 1e-9)))
win = {}
for mask in range(64):
    S = [q for i, q in enumerate(S0) if mask >> i & 1]
    Q = math.prod(S)
    ind = np.ones(Q, dtype=np.int64)
    for q in S: ind[::q] = 0
    delta = ind.sum() / Q
    c = np.concatenate([[0], np.cumsum(np.tile(ind, TCAP // Q + 3))])
    mn = np.zeros(TCAP + 1, dtype=np.int64); mx = np.zeros(TCAP + 1, dtype=np.int64)
    for T in range(1, TCAP + 1):
        dd = c[T:T + Q] - c[0:Q]; mn[T] = dd.min(); mx[T] = dd.max()
    D = c[:Q + 1] - delta * np.arange(Q + 1)
    win[mask] = (S, Q, delta, mn, mx, float(D.max() - D.min()) + 1e-9)
worst = None; cases = 0
for mask in range(64):
    S, Q, delta, mn, mx, E = win[mask]
    r = 0
    while True:
        lo = 2 * Q * math.prod(RHO[:r]); hi = 2 * Q * math.prod(RHO[:r + 1])
        if lo >= P20: break
        a = max(N0, lo)
        if a < hi:
            cases += 1
            Tlo = T_of(a); assert Tlo >= 1
            ssum = sum(1.0 / RHO[j] for j in range(r)); assert ssum < 1
            if Tlo <= TCAP:
                m = min(int(mn[T]) - sum(int(mx[-(-T // RHO[j])]) for j in range(r)) for T in range(Tlo, TCAP + 1))
                assert m >= 1, (S, r, Tlo, m)
                if worst is None or m < worst[0]: worst = (m, S, r, Tlo, a)
                Tbig = TCAP
            else:
                Tbig = Tlo
            gstar = Tbig * delta * (1 - ssum) - delta * r - E * (1 + r)   # increasing in T
            assert gstar >= 1, (S, r, Tbig, gstar)
        r += 1
print("(2) %d cases (S, r) checked on [N0, P_20);  smallest margin %d at S=%s, r=%d, T>=%d, n>=%.3e"
      % ((cases,) + worst))

# ---------- (3)
X = math.log(4 * P20) ** 3
tau = math.sqrt(P20 - X) / (2 * X)
print("(3) P_20 = %d   tau(P_20) = %.4e   2^19*22+1 = %d   ok = %s" % (P20, tau, 2**19 * 22 + 1, tau > 2**19 * 22 + 1))
assert tau > 2 * (2**19 * 22 + 1)
print("ALL CHECKS PASSED")
