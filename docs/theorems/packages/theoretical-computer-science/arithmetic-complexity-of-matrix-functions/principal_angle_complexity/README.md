# The exact complexity of principal-angle invariants

Research package prepared for ProveIt, 3 December 2026.

## Main results

- **Frame representation.** With orthonormal frames `U` (N × p) and `V` (N × q), 1 ≤ p ≤ q ≤ N/2, the exact computation of any nonconstant analytic separable statistic of the squared principal cosines has a lower bound given by the rectangular matrix multiplication exponent. This is sharp for fixed rational scalar functions without poles on [0,1], logarithmic shift statistics, and every nonconstant fixed rational function of finitely many spectral moments provided p ≥ d+2, where d is the number of moments used.
- **Projector representation.** With the two dense projection matrices P and Q already supplied, and both ranks and coranks proportional to N, the exact scalar exponent is 0 for constants, 2 for nonconstant functions of the first moment alone, and 9/4 for rational moment invariants depending essentially on at least one higher moment. For separable rational statistics this means constant / affine / nonaffine; the analytic lower bound has the same tiers.
- **Representation separation.** At equal ranks proportional to N (e.g. N/4), the squared chordal distance is quadratic in projector coordinates but requires exponent 9/4 in frame coordinates, even on any nonempty relatively open promised domain.
- **Rectangular law.** If p=N^(alpha+o(1)), q=N^(beta+o(1)), 0<=alpha<=beta<=1, the sharp frame exponent for the rational class is `1 + beta + max(0,(1+beta)*alpha-beta)^2/(4*alpha*beta)` with zero correction when alpha*beta=0. The input-linear region ends at alpha=beta/(1+beta). For equal ranks the exponent is 1+alpha+alpha^2/4.

The new reductions are unconditional in terms of geometric border rank/asymptotic rank. The numerical exponents assume the catalogued exact matrix multiplication claims, as instructed. The lower bounds permit bounded-arity C^3 scalar primitives and comparisons, on every nonempty relatively open subset of the promised input manifold. The proof does not use a free change of representation.

## Files

- `paper.tex` / `paper.pdf`: complete theorem statements, proofs, comparisons, examples and further questions.
- `verify_jets.py`: independent exact rational computations in squarefree jet algebras, using SymPy.
- `verification.txt`: recorded successful run. The assertion count includes exhaustive small-dimension inequalities; the core matrix and rational-moment identities are checked separately in the output.
- `SOURCE_MAP.md`: inspected repository sources, blob identifiers, imported inputs and literature screen.
- `PROOF_AUDIT.md`: mathematical dependency and scope checklist.

## Reproduce

Python 3 with SymPy; a LaTeX installation with AMS packages, lmodern, microtype and hyperref.

```sh
python -m pip install sympy
python verify_jets.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The checks use no floating point or randomized claims of correctness; the pseudo-random seed is fixed and the assertions are exact. They check finite instances and dimension inequalities, not the universal analytic continuation argument or the imported exponent theorem. The paper is a human-readable research proof; no Lean formalization or independent peer review has been performed. The limited catalog and literature search did not find the same classification, but global novelty is not established. No repository files were modified.
