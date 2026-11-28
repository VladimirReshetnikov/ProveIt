#!/usr/bin/env python3
"""Exact finite checks for the phase-sensitive Heisenberg compression identity.

This is an independent finite calculation, not a Lean proof and not a GRH check.
Only Python's standard library is required. Coefficients are integer polynomials
in a primitive 2N-th root, reduced modulo the exact cyclotomic polynomial. No
floating-point arithmetic and no division by 2 modulo N are used.

Models: A=(Z/N)^(2r), W(x,z)=X(x)Z(z),
  W(a)W(b) = zeta_N^(z_a dot x_b) W(a+b).
For every isotropic subgroup, a genuine splitting is constructed and checked.
Every ordered pair of isotropic subgroups and every distinct character twist
of its second splitting is checked, in two cocycle gauges. The actual left side
is expanded as a triple sum; the right side uses the induced splitting of K.
"""

from __future__ import annotations

import argparse
import itertools
import json
import time
from collections import defaultdict
from pathlib import Path


# Increasing coefficient order, including the monic leading coefficient.
PHI = {
    4: (1, 0, 1),
    6: (1, -1, 1),
    8: (1, 0, 0, 0, 1),
    12: (1, 0, -1, 0, 1),
}


class Model:
    def __init__(self, n: int, rank: int):
        self.n = n
        self.rank = rank
        self.m = 2 * n
        self.group = tuple(itertools.product(range(n), repeat=2 * rank))
        self.zero = (0,) * (2 * rank)
        self.phi = PHI[self.m]
        self.degree = len(self.phi) - 1
        self.root = tuple(self.reduce_monomial(i) for i in range(self.m))

    def reduce_monomial(self, exponent):
        p = [0] * max(self.m, self.degree + 1)
        p[exponent] = 1
        for k in range(len(p) - 1, self.degree - 1, -1):
            c = p[k]
            if c:
                for j in range(self.degree + 1):
                    p[k - self.degree + j] -= c * self.phi[j]
        return tuple(p[: self.degree])

    def add(self, a, b):
        return tuple((x + y) % self.n for x, y in zip(a, b))

    def scale(self, k, a):
        return tuple(k * x % self.n for x in a)

    def cocycle(self, a, b):
        return 2 * sum(a[self.rank + i] * b[i] for i in range(self.rank)) % self.m

    def pairing(self, a, b):
        return (self.cocycle(a, b) - self.cocycle(b, a)) % self.m

    def annihilator(self, subgroup):
        return frozenset(a for a in self.group if all(self.pairing(a, b) == 0 for b in subgroup))

    def extend(self, subgroup, theta, a):
        """Extend one honest splitting across a new commuting cyclic generator."""
        r = 1
        while self.scale(r, a) not in subgroup:
            r += 1
        aa = sum(a[self.rank + i] * a[i] for i in range(self.rank))
        target = theta[self.scale(r, a)]
        candidates = [t for t in range(self.m) if (r * t + aa * r * (r - 1) - target) % self.m == 0]
        assert candidates, (self.n, subgroup, a, "2N-th root does not split this extension")
        t = candidates[0]
        result = {}
        for h in subgroup:
            for j in range(r):
                ja = self.scale(j, a)
                q = self.add(h, ja)
                phase = (theta[h] + j * t + aa * j * (j - 1) + self.cocycle(h, ja)) % self.m
                assert q not in result
                result[q] = phase
        return frozenset(result), result

    def isotropic_subgroups(self):
        start = frozenset([self.zero])
        found = {start: {self.zero: 0}}
        queue = [start]
        for h in queue:
            theta = found[h]
            for a in self.group:
                if a in h or any(self.pairing(a, b) != 0 for b in h):
                    continue
                k, newtheta = self.extend(h, theta, a)
                if k not in found:
                    found[k] = newtheta
                    queue.append(k)
        for h, theta in found.items():
            for a, b in itertools.product(h, repeat=2):
                assert (theta[a] + theta[b] + self.cocycle(a, b) - theta[self.add(a, b)]) % self.m == 0
        return found

    def character_twists(self, subgroup, theta):
        order = sorted(subgroup)
        seen = set()
        for y in self.group:
            values = tuple((theta[l] + self.pairing(y, l)) % self.m for l in order)
            if values not in seen:
                seen.add(values)
                yield dict(zip(order, values))
        assert len(seen) == len(subgroup)

    def gauge(self, a):
        # A deliberately nonsymmetric nonlinear gauge; gamma(0)=0.
        return (sum((i + 1) * x * x for i, x in enumerate(a)) + sum(a) ** 3) % self.m

    def triple_average_numerator(self, i_group, l_group, ti, tl, gauge):
        """Exact coefficients of |I|^2 |L| P_I P_L P_I in the W_gamma basis."""
        out = defaultdict(lambda: [0] * self.degree)

        def c(a, b):
            return (self.cocycle(a, b) + gauge(a) + gauge(b) - gauge(self.add(a, b))) % self.m

        ti = {a: (ti[a] - gauge(a)) % self.m for a in i_group}
        tl = {a: (tl[a] - gauge(a)) % self.m for a in l_group}
        for i, l, j in itertools.product(i_group, l_group, i_group):
            il = self.add(i, l)
            k = self.add(il, j)
            exponent = (ti[i] + tl[l] + ti[j] + c(i, l) + c(il, j)) % self.m
            for q, coeff in enumerate(self.root[exponent]):
                out[k][q] += coeff
        return out

    def verify_pair(self, i_group, l_group, ti, tl, gauge):
        actual = self.triple_average_numerator(i_group, l_group, ti, tl, gauge)
        common = i_group & l_group
        compatible = all(ti[h] == tl[h] for h in common)
        if not compatible:
            assert all(all(c == 0 for c in coeffs) for coeffs in actual.values())
            return False
        l0 = frozenset(l for l in l_group if all(self.pairing(l, i) == 0 for i in i_group))
        tk = {}
        for i, l in itertools.product(i_group, l0):
            k = self.add(i, l)
            phase = (ti[i] + tl[l] + self.cocycle(i, l) - gauge(k)) % self.m
            if k in tk:
                assert tk[k] == phase, "The induced splitting must be well-defined."
            else:
                tk[k] = phase
        k_group = frozenset(tk)
        assert len(k_group) * len(common) == len(i_group) * len(l0)
        for a, b in itertools.product(k_group, repeat=2):
            assert self.pairing(a, b) == 0

        # Denominator-free comparison:
        # |K| numerator(LHS) = |I|^2 |L0| sum_{k∈K} eta_K(k) W_gamma(k).
        for a in set(actual) | set(tk):
            left = [len(k_group) * z for z in actual.get(a, [0] * self.degree)]
            right = [0] * self.degree
            if a in tk:
                right = [len(i_group) ** 2 * len(l0) * z for z in self.root[tk[a]]]
            assert left == right, (self.n, self.rank, i_group, l_group, a, left, right)
        return True

    def run(self):
        start = time.monotonic()
        subgroups = self.isotropic_subgroups()
        compatible = incompatible = 0
        geometry = 0
        twists = {l: tuple(self.character_twists(l, theta)) for l, theta in subgroups.items()}
        for i_group, ti in subgroups.items():
            iperp = self.annihilator(i_group)
            for l_group in subgroups:
                if self.annihilator(l_group) == l_group:
                    l0 = l_group & iperp
                    assert len(l0) * len(i_group) == len(l_group) * len(i_group & l_group)
                    rhs = frozenset(self.add(l, x) for l, x in itertools.product(l_group, iperp))
                    assert self.annihilator(i_group & l_group) == rhs
                    geometry += 1
                for tl in twists[l_group]:
                    for gauge in (lambda _: 0, self.gauge):
                        if self.verify_pair(i_group, l_group, ti, tl, gauge):
                            compatible += 1
                        else:
                            incompatible += 1
        return {
            "N": self.n,
            "symplectic_rank": self.rank,
            "group_order": len(self.group),
            "isotropic_subgroups": len(subgroups),
            "lagrangian_subgroups": sum(self.annihilator(l) == l for l in subgroups),
            "compatible_compression_checks": compatible,
            "incompatible_zero_checks": incompatible,
            "lagrangian_support_and_index_checks": geometry,
            "cocycle_gauges": 2,
            "exact_coefficient_ring": f"Z[zeta_{self.m}] (denominators cleared)",
            "elapsed_seconds": round(time.monotonic() - start, 3),
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    results = [Model(n, r).run() for n, r in ((2, 1), (3, 1), (4, 1), (6, 1), (2, 2))]
    report = {
        "status": "passed",
        "arithmetic": "exact integer cyclotomic polynomial arithmetic; no floating-point coefficients",
        "scope": "finite compression, incompatible-character vanishing, Lagrangian index and translated support; not a Lean or GRH proof",
        "models": results,
        "total_operator_identities": sum(r["compatible_compression_checks"] + r["incompatible_zero_checks"] for r in results),
        "total_support_and_index_checks": sum(r["lagrangian_support_and_index_checks"] for r in results),
    }
    payload = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.write_text(payload)
    print(payload, end="")


if __name__ == "__main__":
    main()
