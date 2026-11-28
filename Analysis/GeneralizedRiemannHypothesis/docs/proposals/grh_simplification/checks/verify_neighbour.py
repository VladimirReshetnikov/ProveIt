#!/usr/bin/env python3
"""Exact residue checks for the proposed direct neighbour lattice.

Checks primitive-row/dual-line annihilators over Z/N, including composite and
dyadic N. At the two split places choose eta_P=a, eta_Pbar=b with ab=-1 mod N.
The P-side hyperplane is x_e+a*x_t=0; the conjugate pole line is (b,-1).
This verifies finite local identities, not adelic/Lean or GRH statements.
"""

import argparse
import itertools
import json
import math
from pathlib import Path


def dot(x, y, n):
    return sum(a * b for a, b in zip(x, y)) % n


def check(n, rank):
    vectors = tuple(itertools.product(range(n), repeat=rank))
    count = 0
    for a in range(n):
        if math.gcd(a, n) != 1:
            continue
        b = -pow(a, -1, n) % n
        assert (a * b + 1) % n == 0
        row = (1, a) + (0,) * (rank - 2)
        direction = (b, -1 % n) + (0,) * (rank - 2)
        h = {x for x in vectors if dot(row, x, n) == 0}
        g = {tuple(t * z % n for z in direction) for t in range(n)}
        annihilator_h = {y for y in vectors if all(dot(y, x, n) == 0 for x in h)}
        annihilator_g = {x for x in vectors if all(dot(y, x, n) == 0 for y in g)}
        assert annihilator_h == g
        assert annihilator_g == h
        assert len(h) == n ** (rank - 1)
        assert len(g) == n
        # The source's second congruence after c=pi^{-1}x_e:
        # bar(eta)*x_e-x_t=0 iff x_e+eta*x_t=0.
        assert h == {x for x in vectors if (b * x[0] - x[1]) % n == 0}
        # At the conjugate place, the pole part is killed exactly:
        # eta_P*(eta_Pbar*s)-(-s) = (ab+1)s = 0 mod N.
        for s in range(n):
            assert (a * (b * s) + s) % n == 0
        # Each pole residue gives a distinct class modulo the integral lattice,
        # since the target coordinate of the direction is the unit -1.
        assert len({tuple(s * z % n for z in direction) for s in range(n)}) == n
        count += 1
    return {"N": n, "coordinate_rank": rank, "unit_eta_choices": count, "status": "passed"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    models = [check(n, rank) for n in (2, 3, 4, 5, 6, 8, 9) for rank in (2, 3)]
    result = {
        "status": "passed",
        "arithmetic": "exact integer modular arithmetic",
        "scope": "primitive hyperplane/dual pole line, section congruences, residue uniqueness; not a Lean or GRH proof",
        "models": models,
        "total_hyperplane_line_pairs": sum(x["unit_eta_choices"] for x in models),
    }
    text = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
