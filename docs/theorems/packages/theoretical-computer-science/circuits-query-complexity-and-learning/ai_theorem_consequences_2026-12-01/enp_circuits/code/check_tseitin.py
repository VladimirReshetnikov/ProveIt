"""Brute-force check of Lemma 2.2 (Tseitin) and of the constants in the
proof of Theorem 1.5.

1. For random circuits over the full binary basis B_2: the 3-CNF has at
   most 4g+1 clauses, clauses have at most 3 literals, and its number of
   satisfying assignments equals the number of inputs on which the circuit
   outputs 1 (so in particular it is equisatisfiable).
2. m / sqrt(log2 m) is increasing for m >= 2.
3. With gamma = 1/(12 C0 a0^2):  3 C0 m*/sqrt(log2 m*) <= n/2  for
   m* = 2 gamma a0^2 n sqrt(ln n), checked in log-space for ln n >= 1/gamma^2.
"""
import random
from itertools import product
from math import log, log2, sqrt

random.seed(1)
tests = 0
for _ in range(3000):
    nin = random.randint(1, 4)
    g = random.randint(1, 6)
    gates = []  # (truth table of 4 bits, a, b) with a, b indices of earlier wires
    for i in range(g):
        gates.append((random.randrange(16), random.randrange(nin + i), random.randrange(nin + i)))
    def run(x):
        w = list(x)
        for tt, a, b in gates:
            w.append((tt >> (2 * w[a] + w[b])) & 1)
        return w
    clauses = []
    for i, (tt, a, b) in enumerate(gates):
        z = nin + i
        for al, be in product((0, 1), repeat=2):
            h = (tt >> (2 * al + be)) & 1
            # violated exactly when a=al, b=be, z != h
            clauses.append(frozenset({(a, 1 - al), (b, 1 - be), (z, h)}))
    clauses.append(frozenset({(nin + g - 1, 1)}))
    assert len(clauses) <= 4 * g + 1 and all(len(c) <= 3 for c in clauses)
    nv = nin + g
    sat = 0
    for asg in product((0, 1), repeat=nv):
        if all(any(asg[v] == val for v, val in c) for c in clauses):
            sat += 1
    ones = sum(run(x)[-1] for x in product((0, 1), repeat=nin))
    assert sat == ones
    tests += 1
print("tseitin circuits checked:", tests)
f = lambda m: m / sqrt(log2(m))
assert all(f(m + 1) > f(m) for m in range(2, 200000))
print("monotonicity checked for 2 <= m < 200000")
# Part 3 in log-space: the proof takes n so large that gamma*sqrt(ln n) >= 1,
# i.e. L = ln n >= 1/gamma^2.  Then m* = 2 gamma a0^2 n sqrt(L) >= n and
# 3 C0 m*/sqrt(log2 m*) = (n/2) sqrt(L / log2 m*) <= n/2  iff  log2 m* >= L.
from math import log as ln
for C0 in (1, 3, 50):
    for a0 in (1, 7, 1000):
        gamma = 1 / (12 * C0 * a0 ** 2)
        for mult in (1, 1.5, 10, 1e3, 1e9):
            L = mult / gamma ** 2
            log2_ms = (ln(2 * gamma * a0 ** 2) + L + 0.5 * ln(L)) / ln(2)
            assert log2_ms >= L
            assert ln(2 * gamma * a0 ** 2) + 0.5 * ln(L) >= 0  # m* >= n
print("constant check passed")
