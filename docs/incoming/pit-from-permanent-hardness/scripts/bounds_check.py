"""
Numerical checks of the elementary inequalities used in Sections 4 and 5 of the paper.
These are finite spot checks of inequalities that the paper proves in general; they are
included to guard against arithmetic slips, not as proofs.

(1) Theorem 4.3: with
        sigma  = (d+1)^2 (s+1) + 3 n^{3/2}          (size of the circuit for Ghat)
        exact  = (m+1)^2 ( m (d+1)(sigma + 2d + 2) + 2m + m^2 + 1 ) + m^2
    we claim   exact <= B(m,n,s,d) := (m+1)^4 (d+1)^3 (s + 3 + 3 n^{3/2}).
(2) Section 5:  B(m,n,s,d) <= (m+1)^4 N^9  whenever n, s, d <= N and N >= 2.
(3) Lemma 2.1(a): a circuit with s >= 1 gates (+,-,x; inputs free) becomes a list of at
    most 4s+1 entries in the model of the Lean file Statement.lean (variables and
    constants are entries, no subtraction).  We check the count on random circuits.
(4) Illustration of the choice of m in Theorems 5.2-5.4 for hypothetical values of the
    constants (the true constants c_A, c_B, eps are not explicit in the sources).
"""
import math
import random
from fractions import Fraction


def exact_bound(m, n, s, d):
    sigma = (d + 1) ** 2 * (s + 1) + 3 * n ** 1.5
    return (m + 1) ** 2 * (m * (d + 1) * (sigma + 2 * d + 2) + 2 * m + m * m + 1) + m * m


def B(m, n, s, d):
    return (m + 1) ** 4 * (d + 1) ** 3 * (s + 3 + 3 * n ** 1.5)


def check_1_2():
    worst1, worst2 = 0.0, 0.0
    grid = [1, 2, 3, 5, 10, 100, 10 ** 4, 10 ** 8]
    for m in [2, 3, 4, 10, 100, 10 ** 4]:
        for n in grid:
            for s in grid:
                for d in grid:
                    e, b = exact_bound(m, n, s, d), B(m, n, s, d)
                    assert e <= b, (m, n, s, d)
                    worst1 = max(worst1, e / b)
                    N = max(n, s, d, 2)
                    assert b <= (m + 1) ** 4 * N ** 9, (m, n, s, d)
                    worst2 = max(worst2, b / ((m + 1) ** 4 * N ** 9))
    print(f"(1) exact <= B on the grid; max ratio {worst1:.4f}")
    print(f"(2) B <= (m+1)^4 N^9 on the grid; max ratio {worst2:.4f}")


def check_3(trials=2000):
    random.seed(1)
    for _ in range(trials):
        s = random.randint(1, 40)
        nvars = random.randint(1, 10)
        # random circuit: inputs are created on demand
        nodes, used_inputs, gates = [], set(), []
        for g in range(s):
            def pick():
                if gates and random.random() < 0.6:
                    return ('g', random.choice(gates))
                if random.random() < 0.5:
                    return ('v', random.randrange(nvars))
                return ('c', random.randrange(10 ** 6))
            a, b = pick(), pick()
            for t in (a, b):
                if t[0] != 'g':
                    used_inputs.add(t)
            gates.append(g)
            nodes.append((random.choice('+-*'), a, b))
        # translation: one entry per used input, one entry for the constant -1,
        # one entry per + or x gate, two entries per - gate
        entries = len(used_inputs) + 1 + sum(2 if o == '-' else 1 for o, _, _ in nodes)
        assert entries <= 4 * s + 1
    print(f"(3) translated size <= 4s+1 on {trials} random circuits")


def illustrate():
    print("(4) illustration with hypothetical constants (NOT the true ones):")
    print("    hardness A: (m^{c (log2 m)^{1/3}} - 1)/4 with c = 1")
    print("    hardness B: exp(c (ln m)^2/(ln ln m)^2) with c = 1")
    print("    hardness C: 2^{m^eps} with eps = 1/2")
    print("    log2 N | least log2 m (A)   log2 log2 |H| (A) | least log2 m (B)   log2 log2 |H| (B)"
          " | least m (C)   log2 log2 |H| (C)")
    for LN in [10, 20, 50, 100, 1000, 10 ** 4, 10 ** 6]:
        row = [f"{LN:7d}"]
        # all comparisons in log2 to avoid overflow; N = 2^LN, need hardness > (m+1)^4 N^9
        def need(log2m):
            return 4 * math.log2(2 ** log2m + 1) + 9 * LN if log2m < 60 else 4 * log2m + 9 * LN
        # A
        mu = 1
        while not (mu ** (4 / 3) - 2 > need(mu) + 0.01):
            mu += 1
        row.append(f"{mu:10d} {math.log2(2.0) + 4 * mu + math.log2(LN):18.1f}")
        # B  (natural logs): c (ln m)^2/(ln ln m)^2 > ln((m+1)^4 N^9)
        mu = 2
        while True:
            lm = mu * math.log(2)
            if lm > math.e and lm ** 2 / math.log(lm) ** 2 > need(mu) * math.log(2):
                break
            mu += 1
        row.append(f"{mu:10d} {math.log2(2.0) + 4 * mu + math.log2(LN):18.1f}")
        # C: m^eps > log2((m+1)^4 N^9)
        m = 2
        while not (m ** 0.5 > 4 * math.log2(m + 1) + 9 * LN):
            m = int(m * 1.01) + 1
        row.append(f"{m:12d} {math.log2(2.0) + 4 * math.log2(m) + math.log2(LN):18.1f}")
        print("    " + " | ".join(row))
    # crossover with the trivial hitting set {0..N}^N:  2 m^4 < N, i.e. 4 log2 m + 1 < log2 N
    def least_mu_B(LN):
        mu = 2
        while True:
            lm = mu * math.log(2)
            if lm > math.e and lm ** 2 / math.log(lm) ** 2 > (4 * mu + 9 * LN) * math.log(2):
                return mu
            mu += 1
    def least_mu_A(LN):
        mu = 1
        while not (mu ** (4 / 3) - 2 > 4 * mu + 9 * LN + 0.01):
            mu += 1
        return mu
    for name, fn in (("A", least_mu_A), ("B", least_mu_B)):
        LN = 1000
        while 4 * fn(LN) + 1 >= LN:
            LN = int(LN * 1.05)
        print(f"    hardness {name} (c = 1): 2 m^4 < N first holds near log2 N = {LN}")
    print("    (log2 log2 |H| is computed from |H| <= (N+1)^{2 m^4};  for comparison, the trivial")
    print("     hitting set (d+1)^n with n = d = N has log2 log2 = log2 N + log2 log2 N.)")


if __name__ == '__main__':
    check_1_2()
    check_3()
    illustrate()
