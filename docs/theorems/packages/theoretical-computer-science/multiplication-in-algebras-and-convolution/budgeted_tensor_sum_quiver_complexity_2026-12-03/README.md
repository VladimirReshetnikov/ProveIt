# A budgeted asymptotic sum theorem for matrix multiplication

Research note — 3 December 2026

Read `paper.pdf` (10 pages), or edit `paper.tex`. The manuscript proves a general resource-constrained extremal theorem for rectangular matrix-multiplication batches and sharp output-sensitive complexity for homogeneous products in matrix-valued truncated quiver algebras.

## Main results

* **Budget consolidation.** For any fixed list of nonnegative monomial resource rows, the exact worst-case arithmetic exponent is the maximum of `t + Omega(x,y,z)` on a four-variable budget polytope. The maximum feasible asymptotic rank is within the absolute factor `2^(13/4)` of the corresponding continuous envelope. Identical products suffice for the lower witness. For degree-at-most-two resource rows, a single product suffices, with factor `2^(9/4)`.
* **Four-budget law.** For aggregate squared middle-index size, first input dimension, second input dimension and output dimension with exponents `(s,p,q,u)`, the exact worst-case exponent is the maximum of `Omega(x,y,z)` subject to `2y<=s`, `x+y<=p`, `y+z<=q`, `x+z<=u` and nonnegative indices. It is computable from at most 35 active-set intersections. The theorem includes a sharp radical--radical realization in a three-vertex length-two quiver.
* **Output-sensitive transition.** Set `h=sigma/2`, take both input caps `N`, output cap `N^tau`, semisimple cap `N^sigma`, and `0<=sigma,tau<=1`. The exponent is `h+tau` until `tau=1-h`, then 1 until `tau=1-h^2`, then `1+(tau-1+h^2)^2/(4h(1-h)(tau-1+h))`. The superlinear threshold is exactly `tau>1-sigma^2/4`.
* **Full truncated path multiplication.** An exact layer decomposition into independent rectangular products gives a complete instance exponent for arbitrary cyclic or acyclic quivers with subpolynomial length cutoff. The worst-case dimension/semisimple-dimension exponent is `1+sigma^2/(8(2-sigma))`, extending the already-catalogued square-zero curve to this higher-nilpotency class. A single scalar trilinear readout has the same exponent.

## Contents

- `paper.tex`, `paper.pdf` — complete manuscript, hypotheses, proofs and references.
- `verify.py`, `verification.json` — exact rational and finite-field regression checks and recorded output.
- `budget_solver.py`, `example_budget.json`, `example_result.json` — exact rational exponent calculator and worked example.
- `SOURCES.md` — exact catalog paths, retrieved blob identifiers where available, comparison and assumption scope.
- `PROOF_AUDIT.md` — proof-critical checks, limitations and validation summary.
- `Makefile`, `SHA256SUMS` — reproducibility and integrity.

## Reproduce

Python 3.8+ standard library and a pdfLaTeX installation with common AMS, Latin Modern, microtype, geometry, booktabs, fancyhdr and hyperref packages suffice.

```sh
sha256sum -c SHA256SUMS
python3 verify.py
python3 budget_solver.py example_budget.json
make pdf
```

The solver input contains rational strings or integers, not floating-point approximations. For a general list of resource monomials, specify `rows` and `budgets`; the latter are logarithmic scaling exponents, not raw dimensions. It returns the exact rational exponent and an extremizing log shape. If every resource row has degree at most two, it automatically applies the one-block theorem. Rebuilding the PDF can change metadata.

## Scope and novelty status

The recent rectangular law and exact sum formula are accepted as stipulated, not independently verified. The square-zero specialization was found in the December 2 algebra package during the overlap check; we explicitly do not claim it as new. The new candidate contributions are the general budgeted sum theorem, its consolidation corollary, the four-resource phase diagram and the extension to higher radical layers and truncated cyclic quivers. The proofs are mathematical, not machine-formalized or independently peer reviewed. The literature and repository search was targeted rather than an exhaustive historical priority search. The new result concerns known path coordinates, not arbitrary algebra relations, unknown sparse outputs, arbitrary-basis preprocessing, exact endpoint time bounds or bit complexity. No repository files were modified.
