#!/usr/bin/env python3
"""Exact algebraic checks accompanying report.tex.

These check finite algebra and explicit constants. They do not typecheck Lean,
establish the lattice-counting theorem, or certify the full GRH development.
Run with Python 3 and SymPy. Output is deterministic.
"""
from fractions import Fraction
import json
from pathlib import Path
import sympy as s

OUT = Path(__file__).resolve().parent
checks = {}

def require(name, condition):
    assert bool(condition), name
    checks[name] = True

require("small_set_mass_below_three_halves", Fraction(36, 25) < Fraction(3, 2))
require("small_set_tail_below_one_half", Fraction(11, 25) < Fraction(1, 2))
require("pair_mass_below_three_halves", Fraction(12, 11) ** 4 < Fraction(3, 2))
require("two_minimal_place_weights", 2 * Fraction(1, 4 * 3) == Fraction(1, 6))
require("rank_one_M3_pair_mass", (1 + Fraction(1, 8)) / (1 - Fraction(1, 8)) == Fraction(9, 7))
require("rank_one_pair_mass_below_three_halves", Fraction(9, 7) < Fraction(3, 2))

m, r, k, t, j, D = s.symbols("m r k t j D", integer=True)
p, C, F = 4*m, 5*m, 20*m+5
V1, V2 = r+C+F, 5*r-C-F
dplus, dminus, dmain = p/2, m/2, (r+F)/2
first_exp = j+(t+k-1)/2
none_exp = first_exp-dmain-p
padded_exp = D+V1+p-m
anti = D+V1+p
hol = D+r+p
rows = {
    "positive_carrier": p, "carrier": C, "flat": F, "first_factor": V1,
    "second_factor": V2, "positive_point": dplus, "negative_point": dminus,
    "third_point": s.expand(dmain.subs(r, k+m-1)),
    "third_character_exponent": s.expand(none_exp.subs(r, k+m-1)),
    "padded_negative_exponent": s.expand(padded_exp),
    "antiholomorphic_negative_weight": s.expand(anti),
    "holomorphic_negative_weight": s.expand(hol),
    "coordinate_degree_coefficient": 26*m+5,
    "determinant_column_bound": 30*m+5,
    "stacked_row_count": r+29*m+5,
}
require("total_target_rank_unchanged", s.expand(V1+V2-6*r) == 0)
require("third_point_identity", s.expand(dmain.subs(r,k+m-1)-(k/2+21*m/2+2)) == 0)
require("third_character_identity", s.expand(none_exp.subs(r,k+m-1)-(j+(t-29*m-5)/2)) == 0)
require("padded_exponent_identity", s.expand(padded_exp-(D+r+28*m+5)) == 0)
require("weight_matching_identity", s.expand(C+F+hol-anti) == 0)

# Source assumptions: m even >=10000; k even >=100m; r=k+m-1; t=5r.
# The substitutions below turn each claimed inequality into a polynomial
# with nonnegative rational coefficients, giving an exact symbolic certificate.
a, b = s.symbols("a b", nonnegative=True)
subst = {m: 10000+2*a, k: 100*(10000+2*a)+2*b}
subst[r] = subst[k]+subst[m]-1
subst[t] = 5*subst[r]
gates = {
    "carrier_Rallis_margin": C-4*(m+1),
    "reproduction_Rallis_margin": F-4*(C+1),
    "main_Rallis_margin": 6*r-4*(r+1),
    "triangle_Rallis_margin": 6*r-4*(r+2),
    "second_factor_Rallis_margin": V2-4*(r+1),
    "first_factor_below_two_r": 2*r-V1,
    "carrier_below_r": r-C,
    "flat_below_r": r-F,
    "coordinate_coefficient_below_r": r-(26*m+5),
    "column_coefficient_below_r": r-(30*m+5),
    "stacked_rows_below_two_r": 2*r-(r+29*m+5),
    "third_character_base_nonnegative": t-29*m-5,
}
certificates = {}
for name, expr in gates.items():
    polynomial = s.Poly(s.expand(expr.subs(subst, simultaneous=True)), a, b)
    require(name, all(c >= 0 for c in polynomial.coeffs()))
    certificates[name] = str(polynomial.as_expr())
require("allranks_new_margin", s.expand((4*j+5)-4*(j+1)) == 1)
require("old_carrier_fails", s.expand(3*m-4*(m+1)) == -m-4)
require("old_reproduction_fails", s.expand((6*m+1)-4*(3*m+1)) == -6*m-3)

# The explicit budget reduction in the report:
# last two terms <= [6*27+9*31] m q log M = 441 m q log M;
# q <= 4 f b, log M <= 22 log b; m <= b.
require("budget_coordinate_coefficient", 6*27+9*31 == 441)
require("budget_large_terms", 200*22+441*4*22 == 43208)
require("budget_total_coefficient", 43208+14 == 43222)
require("degree_coarse_bound", s.expand((27*m-(26*m+5)).subs(m, 5+a)) == a)
require("column_coarse_bound", s.expand((31*m-(30*m+5)).subs(m, 5+a)) == a)

# Exact local product sanity checks (illustrations of the general proof).
local_cases = []
for q in (4, 5, 7, 9, 16, 25):
    for n in (1, 2, 3, 8, 20):
        z = Fraction(1)
        for exponent in range(2, n+2):
            z /= 1-Fraction(1, q**exponent)
        require(f"local_product_q{q}_n{n}", z <= Fraction(12, 11))
        require(f"pair_product_q{q}_n{n}", z**4 < Fraction(3, 2))
        local_cases.append({"q":q, "n":n, "Z_majorant":str(z), "pair_mass_majorant":str(z**4)})

result = {
    "status": "PASS",
    "scope": "Exact symbolic/rational checks only; not a Lean build or proof of GRH.",
    "check_count": len(checks),
    "checks": checks,
    "dimension_formulas": {name:str(s.expand(expr)) for name,expr in rows.items()},
    "nonnegative_polynomial_certificates": certificates,
    "local_product_examples": local_cases,
}
(OUT/"ranks_and_constants_result.json").write_text(json.dumps(result, indent=2)+"\n")
print(f"PASS: {len(checks)} exact checks; results in ranks_and_constants_result.json")
