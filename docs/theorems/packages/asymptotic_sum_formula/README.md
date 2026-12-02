# The exact asymptotic sum formula for matrix multiplication

Research package prepared on 1 December 2026 for the `docs/theorems/packages` collection of
[VladimirReshetnikov/ProveIt](https://github.com/VladimirReshetnikov/ProveIt).

**Paper:** [`paper/paper.pdf`](paper/paper.pdf) (15 pages), source [`paper/paper.tex`](paper/paper.tex).

## What is proved

Notation: `<A,B,C>` is the tensor of (A x B) times (B x C) matrix multiplication, with leg dimensions
`AB, BC, CA`; `R~` is asymptotic rank; and

    eta(a) = 1/(1/a1 + 1/a2 + 1/a3)   (0 if some a_i = 0),      D(a) = a1 + a2 + a3 - eta(a),
    cA     = { a in R^3, a >= 0 : D(a) <= 1 }                    (the "curved simplex").

| Result | Statement | Depends on |
| --- | --- | --- |
| Theorem 1.1 (Lemma 2.1, Prop. 2.4) | The rectangular exponent function `Omega(x,y,z)` of the imported formula is the support function of `cA`: `Omega = max over cA of (x+y)a1 + (y+z)a2 + (z+x)a3`, and it is the least `lambda` with `(x+y, y+z, z+x) <= lambda (1-s1^2, 1-s2^2, 1-s3^2)` for a probability vector `s`. `Omega = (xy+yz+zx)^2/(4xyz)` exactly when `1/x, 1/y, 1/z` satisfy the triangle inequalities; otherwise it is the sum of the two largest of `x,y,z`. Maximisers are explicit and unique in the strict case. | nothing (unconditional) |
| Theorem 1.2 | **Exact asymptotic sum formula.** `R~( (+)_i <A_i,B_i,C_i> ) = max over a in cA of sum_i (A_i B_i)^a1 (B_i C_i)^a2 (C_i A_i)^a3`, over every field. Schönhage's inequality is the value at `a = (3/8,3/8,3/8)`. | Input R |
| Theorem 1.3 | **Spectral hull.** Every point of Strassen's asymptotic spectrum evaluates `<A,B,C>` to `A^(a1+a3-r1) B^(a1+a2-r2) C^(a2+a3-r3)` with `a in cA`, `r >= 0`; every positive point of the surface `D = 1` is realised by a spectral point. | Input R |
| Corollary 1.4 / 4.4 | Asymptotic rank is additive on a direct sum of nondegenerate matrix multiplication tensors iff their shapes `(ln A, ln B, ln C)` are proportional; Schönhage's bound is attained only for balanced families. | Input R |
| Theorem 5.2, Corollary 5.3 | **Asymptotic Alder–Strassen bound.** `R~(A) >= max(dim A, sum_i d_i^(9/4))` for every finite-dimensional unital algebra, with equality `sum_i d_i^(9/4)` for separable algebras; `R~(F[G]) = sum_chi chi(1)^(9/4)` when `|G|` is invertible in `F`. | Input R (only the printed square statements, see Remark 5.4) |
| Theorem 5.6 | **Sharp simultaneous triple product inequality.** For an STPP family `(S_i,T_i,U_i)` in a finite group `G` and every `a in cA`: `sum_i (|S_i||T_i|)^a1 (|T_i||U_i|)^a2 (|U_i||S_i|)^a3 <= sum_chi chi(1)^(9/4)`. | Input R |
| Corollary 5.7 | The strong USP capacity of Cohn–Kleinberg–Szegedy–Umans is at most `4/3^(3/4) = 1.75476...` (conjectured value was `3/2^(2/3) = 1.88988...`). | `omega = 9/4` over C |
| Proposition A.1 | The Lean statement `formalOmega F a b c = ...` is equivalent to the asymptotic-rank form of Input R. | nothing (unconditional) |

Section 5.4 lists direct substitutions (no new argument): `omega(1,1,kappa) = 1 + kappa + 1/(4 kappa)` for
`kappa >= 1/2`, Zwick's `mu = 1/2`, and closed forms for the `k`-clique exponents (`25/8, 4, 9/2` for `k = 4, 5, 6`).

## Imported input (assumed, not proved here)

**Input R** (Theorem 3.2 of the paper): for every field `F` and positive integers `A, B, C`,
`ln R~_F <A,B,C> = Omega(ln A, ln B, ln C)`, where for sorted `x >= y >= z >= 0`

    Omega(x,y,z) = x + y + max(0, (x+y)z - xy)^2 / (4xyz).

Source: OpenAI `math` repository, commit `3344da59991ed94f9ba711217b29c1d760badfa6`, formalization scope note
`lean/docs/107.md` and the statements `square_exponent`, `dual_exponent`, `rectangular_exponent` in
`lean/ComparatorChallenges/MatrixExponent.lean`; reproduced in ProveIt's web catalog under
`docs/theorems/web/openai/theoretical-computer-science/107-…/lean.md` and `379-…/lean.md`.
The file [`IMPORTED_INPUT.md`](IMPORTED_INPUT.md) quotes the statement. The paper makes no claim about its
correctness. Classical published theorems used: Strassen's spectral theorem (1988), Wedderburn's theorem,
Schönhage (1981) for comparison, and Cohn–Kleinberg–Szegedy–Umans (2005), Corollary 3.6, Definition 5.1.

## Relation to existing material

The ProveIt web catalog and the 122 existing packages were searched for overlap on 1 December 2026. The
catalog records the exact square, dual and rectangular exponents, the lower bound
`max{ab, bc, ca, (abc)^(3/4)}` and one universal spectral point; it does not treat direct sums, the dual
description by the curved simplex, algebras, or the group-theoretic consequences. The function `D` coincides
with the function `D_*` of the "tripod principle" in manuscript 379.6; the paper does not use that geometry
and derives everything from the numerical statement of Input R by convex duality.

## Files

    README.md                         this file
    IMPORTED_INPUT.md                 the imported statement, as published, with links
    paper/paper.tex, paper.pdf        the paper
    paper/fig_exponent.pdf, fig_simplex.pdf
    verification/mmsum.py             reference implementation (Omega, D, maximisers, direct sums)
    verification/verify_identities.py exact symbolic and rational checks      -> identities_report.txt
    verification/verify_numeric.py    numerical duality and consistency checks -> numeric_report.txt
    verification/make_figures.py      regenerates the two figures

## Reproducing

    pip install numpy scipy sympy matplotlib
    cd verification
    python3 verify_identities.py      # 19 checks, exact; a few seconds
    python3 verify_numeric.py         # 37 checks; about 15 seconds
    python3 make_figures.py
    cd ../paper && latexmk -pdf paper.tex

Both verification scripts exit with status 0 only if every check passes. Recorded outputs are included.

## What the computations do and do not show

- They confirm every algebraic identity used in Section 2 symbolically, and test the duality statements on
  large random samples and against two independent numerical optimisers. Section 2 is nevertheless proved
  in full in the paper; the proofs do not rely on the computations.
- They test the compatibility of Input R with classical facts: predicted asymptotic ranks lie between the
  largest flattening rank and the classical rank upper bounds for `<2,2,2>, <2,2,3>, <2,3,3>, <3,3,3>, <2,2,4>`,
  and for Schönhage's tensors `<k,1,n> (+) <1,(k-1)(n-1),1>` the formula returns exactly the known border
  rank `kn+1` for all `2 <= k <= n <= 12`.
- They are not a verification of Input R.

## Status

Not peer reviewed and not formalized. Results other than Theorem 1.1 and Proposition A.1 are conditional on
Input R.
