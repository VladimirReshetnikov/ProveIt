#!/usr/bin/env python3
"""Exact free-bilinear checks for the proposed cochain simplification.

This is a symbolic calculation, not a Lean build or a proof of the repository's
p-adic hypotheses.  B has distinct, ordered U and V inputs.  Group letters g,h
do not commute.  The letter p denotes Frobenius, commutes with g,h, and fixes
the four named cocycle values.  All coefficients are arbitrary integers.

Run: python3 check_bilinear_identities.py [--output checks.json]
Only Python's standard library is needed.
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path


def clean(c):
    return Counter({k: v for k, v in c.items() if v})


# Atom = (module, action word, name).  No relation exchanges the B inputs.
FIXED = {("U", "ag"), ("U", "ah"), ("V", "bg"), ("V", "bh")}


def act_atom(word, atom):
    module, old, name = atom
    letters = tuple(word) + old
    p_count = letters.count("p")
    other = tuple(c for c in letters if c != "p")
    if (module, name) in FIXED:
        p_count = 0
    return module, ("p",) * p_count + other, name


@dataclass
class Vec:
    module: str
    terms: Counter

    def __add__(self, rhs):
        assert self.module == rhs.module
        c = self.terms.copy()
        c.update(rhs.terms)
        return Vec(self.module, clean(c))

    def __neg__(self):
        return Vec(self.module, Counter({k: -v for k, v in self.terms.items()}))

    def __sub__(self, rhs):
        return self + -rhs

    def act(self, word):
        c = Counter()
        for atom, n in self.terms.items():
            c[act_atom(word, atom)] += n
        return Vec(self.module, clean(c))


def var(module, name):
    return Vec(module, Counter({(module, (), name): 1}))


@dataclass
class Expr:
    terms: Counter

    def __add__(self, rhs):
        c = self.terms.copy()
        c.update(rhs.terms)
        return Expr(clean(c))

    def __neg__(self):
        return Expr(Counter({k: -v for k, v in self.terms.items()}))

    def __sub__(self, rhs):
        return self + -rhs

    def scale(self, n):
        return Expr(clean(Counter({k: n * v for k, v in self.terms.items()})))

    def act(self, word):
        c = Counter()
        for atom, n in self.terms.items():
            if atom[0] == "B":
                _, left, right = atom
                c[("B", act_atom(word, left), act_atom(word, right))] += n
            else:
                assert atom[0] == "Q"
                c[("Q", act_atom(word, atom[1]))] += n
        return Expr(clean(c))


def zero():
    return Expr(Counter())


def B(left, right):
    assert left.module == "U" and right.module == "V"
    c = Counter()
    for a, n in left.terms.items():
        for b, m in right.terms.items():
            c[("B", a, b)] += n * m
    return Expr(clean(c))


def qvar(name):
    return Expr(Counter({("Q", ("Q", (), name)): 1}))


def d0(expr, word="g"):
    return expr.act(word) - expr


u, w, du = (var("U", s) for s in ("u", "w", "du"))
v, wp, dv = (var("V", s) for s in ("v", "wp", "dv"))
ag, ah = (var("U", s) for s in ("ag", "ah"))
bg, bh = (var("V", s) for s in ("bg", "bh"))
avals = {"g": ag, "h": ah, "gh": ag + ah.act("g")}
bvals = {"g": bg, "h": bh, "gh": bg + bh.act("g")}


def shifted_a(x, t="g"):
    return avals[t] + x.act(t) - x


def shifted_b(x, t="g"):
    return bvals[t] + x.act(t) - x


def H(x, z, t="g"):
    return B(avals[t], z.act(t)) - B(x, bvals[t]) - B(x, z.act(t) - z)


def d1(cochain):
    return cochain("h").act("g") - cochain("gh") + cochain("g")


checks = []


def check(name, lhs, rhs):
    residual = lhs - rhs
    assert not residual.terms, (name, residual.terms)
    checks.append({"name": name, "result": "PASS", "residual_terms": 0})


# Keeping the cocycle equations is the only simplification of a_gh and b_gh.
cup = B(ag, bh.act("g"))
shifted_cup = B(shifted_a(u), shifted_b(v, "h").act("g"))
check("bilinear_cup_homotopy", d1(lambda t: H(u, v, t)), cup - shifted_cup)

check("horizontal_change", H(u + du, v) - H(u, v), -B(du, shifted_b(v)))
check("vertical_change", H(u, v + dv) - H(u, v),
      B(shifted_a(u), dv.act("g")) - d0(B(u, dv)))
check("frobenius_covariance", H(u, v).act("p"), H(u.act("p"), v.act("p")))

y = qvar("y")
check("d_squared_on_zero_cochain", d1(lambda t: d0(y, t)), zero())

# This is exactly source f after applying wittFst_smul to each extension.
source_f = (B(u.act("g") + ag, v.act("g"))
            - (B(u, v) - y).act("g")
            - B(u, v.act("g") + bg - v) - y)
check("source_f_equals_H_plus_dy", source_f, H(u, v) + d0(y))
check("corrected_cochain_coboundary", d1(lambda t: H(u, v, t) + d0(y, t)),
      cup - shifted_cup)

# Four errors, with precisely the orientations in CupProductBound.lean.
pu, pv = u.act("p"), v.act("p")
q = B(w, pv - wp) + B(u, wp - v)
e1 = B(pu - w, shifted_b(pv))
e2 = B(shifted_a(w), (pv - wp).act("g"))
e3 = B(w - u, shifted_b(wp))
e4 = B(shifted_a(u), (wp - v).act("g"))
error = -e1 + e2 - e3 + e4
check("four_move_signed_error", H(u, v).act("p") - H(u, v) + d0(q), error)


def impose_phi_y(expr, phi_difference):
    """Substitute phi(y) = y + phi_difference, commuting g,h with phi."""
    out = zero()
    for atom, n in expr.terms.items():
        if atom[0] == "Q" and atom[1][2] == "y":
            word = atom[1][1]
            p_count = word.count("p")
            assert p_count <= 1
            if p_count:
                other = tuple(c for c in word if c != "p")
                out += (y + phi_difference).act(other).scale(n)
                continue
        out += Expr(Counter({atom: n}))
    return out


F = H(u, v) + d0(y)
check("corrected_frobenius_after_phi_y_minus_y_equals_q",
      impose_phi_y(F.act("p") - F, q), error)

# An arbitrary six-edge alternating path tests telescoping with six distinct
# intermediate coordinates.  The all-length statement follows by induction
# from horizontal_change and vertical_change, as proved in the report.
u0, u1 = var("U", "u0"), var("U", "u1")
v0, v1 = var("V", "v0"), var("V", "v1")
vertices = [(pu, pv), (u0, pv), (u0, v0), (u1, v0), (u1, v1), (u, v1), (u, v)]
path_q, path_error = zero(), zero()
for j, ((x0, z0), (x1, z1)) in enumerate(zip(vertices, vertices[1:])):
    if z0 == z1:
        edge_q = zero()
        edge_error = B(x0 - x1, shifted_b(z0))
    else:
        assert x0 == x1
        edge_q = B(x0, z0 - z1)
        edge_error = B(shifted_a(x0), (z1 - z0).act("g"))
    check(f"finite_path_edge_{j + 1}", H(x1, z1) - H(x0, z0),
          edge_error + d0(edge_q))
    path_q += edge_q
    path_error += edge_error
check("finite_path_telescoping", H(u, v) - H(pu, pv), path_error + d0(path_q))

# Sanity/mutation tests: the checker must detect the tempting sign errors.
assert u.act("gh") != u.act("hg"), "G was accidentally made commutative"
assert (d1(lambda t: H(u, v, t)) - (shifted_cup - cup)).terms
assert (impose_phi_y((H(u, v) - d0(y)).act("p") - (H(u, v) - d0(y)), q)
        - error).terms
assert (H(u, v + dv) - H(u, v)
        - (B(shifted_a(u), dv.act("g")) + d0(B(u, dv)))).terms

result = {
    "status": "PASS",
    "kind": "exact symbolic expansion in free additive groups with an ordered biadditive pairing",
    "checks": checks,
    "check_count": len(checks),
    "mutation_checks": 4,
    "assumptions_encoded": [
        "biadditivity; B inputs remain ordered and belong to different modules",
        "G-equivariance of B; no relation gh=hg",
        "Frobenius-equivariance of B and commutation of Frobenius with G",
        "Frobenius fixes a_g,a_h,b_g,b_h",
        "a_gh=a_g+g*a_h and b_gh=b_g+g*b_h",
        "phi(y)-y=q only in the explicitly named corrected-Frobenius check"
    ],
    "not_verified": [
        "Lean elaboration or kernel checking",
        "repository-specific p-adic hypotheses",
        "the full GRH proof",
        "an implementation patch or net line savings"
    ]
}

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    data = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(data)
    print(data, end="")
