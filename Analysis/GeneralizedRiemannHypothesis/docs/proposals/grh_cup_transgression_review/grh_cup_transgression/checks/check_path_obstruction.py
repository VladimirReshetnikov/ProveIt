#!/usr/bin/env python3
"""Exact countermodel to deleting safe paths from the abstract criterion.

G=C2, U=V=Z/4 with sign action, Q=Z[1/2]/Z with trivial action.
phi_U=-1, phi_V=1, phi_Q=3, B(u,v)=uv/4 modulo Z.

The infinite exact sequence is proved in path_obstruction.md. All remaining
finite group/module/pairing/path calculations are exhaustive and use Fraction.
This is a generic algebraic countermodel, not actual crystalline source data.
"""

import argparse
from collections import deque
from fractions import Fraction
import itertools
import json
from pathlib import Path


G = range(2)
Z4 = range(4)


def q(x):
    return Fraction(x) % 1


def act(g, x):
    return ((-1) ** g * x) % 4


def B(x, y):
    return q(Fraction(x * y, 4))


def a(g):
    return 2 * g


def b(g):
    return g


def phi_u(x):
    return (-x) % 4


def phi_v(x):
    return x % 4


def phi_q(x):
    return q(3 * x)


def D(x):
    return q(2 * x)


def shifted_a(u, g):
    return (a(g) + act(g, u) - u) % 4


def shifted_b(v, g):
    return (b(g) + act(g, v) - v) % 4


def H(u, v, g):
    return q(B(a(g), act(g, v)) - B(u, b(g)) - B(u, act(g, v) - v))


def cup(g, h):
    return B(a(g), act(g, b(h)))


def safe_horizontal(u0, u1, v):
    return all(B(u0 - u1, shifted_b(v, g)) == 0 for g in G)


def safe_vertical(u, v0, v1):
    return all(B(shifted_a(u, g), act(g, v0 - v1)) == 0 for g in G)


def cup_safe(u, v):
    return all(B(shifted_a(u, g), act(g, shifted_b(v, h))) == 0
               for g, h in itertools.product(G, repeat=2))


checks = []


def check(name, condition):
    assert condition, name
    checks.append({"name": name, "result": "PASS"})


check("cocycle_equations", all(
    a((g + h) % 2) == (a(g) + act(g, a(h))) % 4
    and b((g + h) % 2) == (b(g) + act(g, b(h))) % 4
    for g, h in itertools.product(G, repeat=2)))
check("frobenius_fixes_cocycles", all(phi_u(a(g)) == a(g) and phi_v(b(g)) == b(g) for g in G))
check("pairing_G_equivariance", all(B(act(g, x), act(g, y)) == B(x, y)
      for g, x, y in itertools.product(G, Z4, Z4)))
check("pairing_frobenius_equivariance", all(B(phi_u(x), phi_v(y)) == phi_q(B(x, y))
      for x, y in itertools.product(Z4, repeat=2)))
check("pairing_biadditivity", all(
    B((x + y) % 4, z) == q(B(x, z) + B(y, z))
    and B(z, (x + y) % 4) == q(B(z, x) + B(z, y))
    for x, y, z in itertools.product(Z4, repeat=3)))

endpoint = (1, 0)
start = (phi_u(endpoint[0]), phi_v(endpoint[1]))
check("translated_cup_safety", cup_safe(*endpoint))
check("original_cup_nonzero", cup(1, 1) == Fraction(1, 2))
check("H_is_a_Q_primitive", all(
    q(H(*endpoint, h) - H(*endpoint, (g + h) % 2) + H(*endpoint, g)) == cup(g, h)
    for g, h in itertools.product(G, repeat=2)))
check("H_frobenius_defect_nonzero", D(H(*endpoint, 1)) == Fraction(1, 2))

# The coefficient map A=Z/2 -> Q sends t to t/2. A and Q have trivial G action.
def A_coboundary(kappa, g, h):
    return (kappa[h] - kappa[(g + h) % 2] + kappa[g]) % 2


check("no_A_primitive", not any(
    all(q(Fraction(A_coboundary(kappa, g, h), 2)) == cup(g, h)
        for g, h in itertools.product(G, repeat=2))
    for kappa in itertools.product(range(2), repeat=2)))

vertices = list(itertools.product(Z4, repeat=2))
adj = {x: set() for x in vertices}
for u, v in vertices:
    for u1 in Z4:
        if safe_horizontal(u, u1, v):
            adj[(u, v)].add((u1, v))
    for v1 in Z4:
        if safe_vertical(u, v, v1):
            adj[(u, v)].add((u, v1))

queue = deque([start])
reachable = {start}
while queue:
    for x in adj[queue.popleft()]:
        if x not in reachable:
            reachable.add(x)
            queue.append(x)
check("all_safe_horizontal_edges_preserve_u", all(
    safe_horizontal(u0, u1, v) == (u0 == u1)
    for u0, u1, v in itertools.product(Z4, repeat=3)))
check("no_safe_path", endpoint not in reachable)
check("reachable_component_exact", reachable == {(3, v) for v in Z4})
check("no_frobenius_fixed_cup_safe_endpoint", all(
    not cup_safe(u, v) for u, v in vertices if phi_u(u) == u and phi_v(v) == v))

# In this trivial Q action, delta(y)=0 for every y. Changing a Q primitive by a
# 1-cocycle adds either 0 or 1/2 at s, and D kills either possibility.
check("both_Q_primitives_have_same_obstruction", all(
    D(q(H(*endpoint, 1) + z)) == Fraction(1, 2) for z in [0, Fraction(1, 2)]))

def four_error(w, wp):
    u, v = endpoint
    pu, pv = phi_u(u), phi_v(v)
    e1 = B(pu - w, shifted_b(pv, 1))
    e2 = B(shifted_a(w, 1), act(1, pv - wp))
    e3 = B(w - u, shifted_b(wp, 1))
    e4 = B(shifted_a(u, 1), act(1, wp - v))
    return q(-e1 + e2 - e3 + e4)


check("no_error_cancellation_for_any_intermediate_corners", all(
    four_error(w, wp) == Fraction(1, 2) for w, wp in itertools.product(Z4, repeat=2)))

# A finite sanity check of the closed-form right inverse to D; the proof for
# every dyadic rational is the identity 2*(x/2)=x, not this enumeration.
sample_q = {Fraction(n, 256) for n in range(256)}
check("closed_form_D_right_inverse_sample", all(D(x / 2) == x for x in sample_q))

result = {
    "status": "PASS",
    "kind": "exact algebraic countermodel with exhaustive finite component checks",
    "check_count": len(checks),
    "checks": checks,
    "G": "C2",
    "U_and_V": "Z/4 with sign G action",
    "Q": "Z[1/2]/Z with trivial G action",
    "A": "Z/2 embedded as {0,1/2}",
    "phi_U": "-1",
    "phi_V": "1",
    "phi_Q": "3",
    "pairing": "B(u,v)=u*v/4 modulo Z",
    "cocycles": {"a(s)": 2, "b(s)": 1},
    "endpoint": endpoint,
    "frobenius_start": start,
    "reachable_vertices": sorted(reachable),
    "H(s)": str(H(*endpoint, 1)),
    "cup(s,s)": str(cup(1, 1)),
    "D_H(s)": str(D(H(*endpoint, 1))),
    "scope": "Rules out a shortcut using only the abstract quotient/cocycle hypotheses; does not assert anything false or obstructed for the repository's actual crystalline data."
}

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    data = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(data)
    print(data, end="")
