#!/usr/bin/env python3
"""
Numerical checks for Section 6 of the paper (bosonic broadcast capacity).

  * g(x) = (x+1) log(x+1) - x log x and its inverse;
  * convexity of  x -> g(eta * g^{-1}(x))  for 0 <= eta <= 1 (used in the
    converse, Lemma 6.2: the paper proves it; here it is checked on a grid);
  * the converse inequality for randomly generated thermal ensembles: every
    pair (sum_i p_i S(B_i),  S(C) - sum_i p_i S(C_i)) lies in the region
        R_B <= g(eta beta N),  R_C <= g((1-eta) N) - g((1-eta) beta N);
  * a table of boundary points of the region and of the gain over
    time-sharing between the two single-user capacities.

Requires numpy and scipy only.  Entropies are in nats.
"""
import numpy as np
from scipy.optimize import brentq


def g(x):
    x = np.asarray(x, dtype=float)
    out = np.zeros_like(x)
    pos = x > 0
    out[pos] = (x[pos] + 1) * np.log(x[pos] + 1) - x[pos] * np.log(x[pos])
    return out if out.shape else float(out)


def ginv(y):
    if y <= 0:
        return 0.0
    return brentq(lambda x: float(g(x)) - y, 0.0, 1e12, xtol=1e-14, rtol=1e-14)


print("1. Convexity of f_eta(x) = g(eta * g^{-1}(x)).  With k = g^{-1}(x),")
print("   f'(x) = eta g'(eta k) / g'(k) = eta log(1 + 1/(eta k)) / log(1 + 1/k) =: h_eta(k);")
print("   f is convex iff h_eta is nondecreasing in k (checked on a logarithmic grid).")
ks = np.logspace(-8, 8, 160001)
worst = np.inf
for eta in [0.01, 0.05, 0.1, 0.25, 0.5, 0.75, 0.9, 0.99, 0.999]:
    h = eta * np.log1p(1.0 / (eta * ks)) / np.log1p(1.0 / ks)
    d = np.diff(h)
    worst = min(worst, d.min())
    print(f"   eta = {eta:5.3f}: min increment of h = {d.min(): .3e},  h(1e-8) = {h[0]:.6f},  h(1e8) = {h[-1]:.6f}")
assert worst > -1e-13
print("   h_eta increases from eta to 1: consistent with Lemma 6.2")

print()
print("2. Converse inequality on random thermal ensembles")
rng = np.random.default_rng(7)
viol = 0
trials = 20000
for _ in range(trials):
    eta = rng.uniform(0.5, 1.0)
    N = rng.uniform(0.01, 20.0)
    m = rng.integers(1, 6)
    p = rng.dirichlet(np.ones(m))
    frac = rng.uniform(0, 1, size=m)             # conditional signal fractions
    # conditional Bob states: thermal, mean eta*frac_i*N; Charlie: (1-eta)*frac_i*N
    RB = float(np.sum(p * g(eta * frac * N)))
    RC = float(g((1 - eta) * N)) - float(np.sum(p * g((1 - eta) * frac * N)))
    beta = ginv(RB) / (eta * N)                  # defined by RB = g(eta beta N)
    bound = float(g((1 - eta) * N)) - float(g((1 - eta) * beta * N))
    if RC > bound + 1e-9:
        viol += 1
print(f"   {trials} random ensembles, violations of R_C <= g((1-eta)N) - g((1-eta) beta N): {viol}")
assert viol == 0

print()
print("3. Boundary of the capacity region, eta = 0.8, N = 5 photons per use (nats per use)")
eta, N = 0.8, 5.0
CB, CC = float(g(eta * N)), float(g((1 - eta) * N))
print(f"   single-user capacities: Bob g(eta N) = {CB:.4f},  Charlie g((1-eta) N) = {CC:.4f}")
print(f"   {'beta':>6} {'R_B':>9} {'R_C':>9} {'time-sharing R_C at this R_B':>30} {'gain':>8}")
for beta in [0.0, 0.1, 0.25, 0.5, 0.75, 0.9, 1.0]:
    RB = float(g(eta * beta * N))
    RC = CC - float(g((1 - eta) * beta * N))
    ts = CC * (1 - RB / CB)
    print(f"   {beta:>6.2f} {RB:>9.4f} {RC:>9.4f} {ts:>30.4f} {RC - ts:>8.4f}")
