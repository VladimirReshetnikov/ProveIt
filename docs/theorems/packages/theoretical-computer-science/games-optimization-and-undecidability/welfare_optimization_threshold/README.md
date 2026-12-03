# The four-player threshold for rational welfare optimization

Research package, December 1, 2026. Start with `paper.pdf` (full mathematical proof); `paper.tex` is the complete LaTeX source.

## Main contributions

* An unconditional exact rational-closure algorithm for global and local maxima and second-order stationary points of any rational cubic on a rational simplex. It includes boundary points and degenerate critical cones, not just full-support points. It decides existence, existence of a second rational point, and computes algebraic linear-observable suprema and Hausdorff nets of nonempty rational closures.
* An explicit quartic identical-payoff game compiler with a known rational optimum, an additional known algebraic optimum, a rational switch separating the anchor from all other rational symmetric equilibria, and an all-real near-uniformity guarantee. Rational equilibria, rational local/global optima, and rational second-order stationary points coincide. Each non-anchor rational point decodes to a rational solution of the input quadratic list, and every input solution has infinitely many lifts.
* Conditional on the catalogued negative solution of H10(Q), the exact three-versus-four-player threshold for higher-order rational welfare optimization, including undecidability of a second optimum despite a supplied rational optimum. Conditional on the degree refinement, the nonempty rational-closure approximation and marked-coordinate approximation problems have uniform oracle degree 0'.

The lower-degree algorithm, the compiler, and the reductions are proved without assuming the arithmetic undecidability claim. The hardness conclusions are explicitly conditional on family 004. This is a contribution relative to the inspected ProveIt sources and the cited literature, not a claim of verified world priority. Existing convex cubic local-minimum results and rational convex-semialgebraic feasibility algorithms are acknowledged. The paper extends their mechanism to arbitrary active critical faces. The earlier catalogued four-player elliptic gate and three-player Nash results are credited. No Lean/Rocq verification or external peer review was performed. The GRH material was not necessary for this result.

## Files and reproduction

* `paper.tex`, `paper.pdf`: manuscript and compiled PDF.
* `compiler.py`: exact sparse compiler using Python's standard library; computes rational payoffs by polarization on demand. Output contains the polynomial and scales, not the entire dense tensor. The `--unanchored` option removes the known rational branch for the existence reduction. The algebraic witness is recorded in `real` as pairs `[a,b]` for `a+b*sqrt(2)`.
* `verify.py`: symbolic checks using SymPy, with exact rational example tests (three quadratic systems, two switch modes each). Includes the boundary counterexample illustrating why critical-face filtering is needed. These checks do not replace the general proofs.
* `examples/`: source inputs and compiled anchored game data. A term `[coefficient, [i,j]]` denotes coefficient times variable `i` times variable `j`, using zero-based indices; `[]` means a constant. In the compiled sparse potential the monomials refer to centered affine coordinates, in the order defined by the manuscript.
* `verification.txt`: recorded output of the actual executed verification run.
* `source_ledger.json`: source paths, blob identifiers, and dependency roles.
* `proof_audit.md`: a local audit of proof obligations, limitations and known overlap.
* `SHA256SUMS`: integrity manifest.

Run (Python 3.10+, SymPy for verification only):

```
python compiler.py examples/linear_yes.json --output game.json
python compiler.py examples/sqrt2_no.json --unanchored --output unanchored.json
python -m pip install sympy
python verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The compiler does not implement quantifier elimination or decide H10(Q). The cubic algorithm is given mathematically; a production implementation would require exact real-algebraic quantifier elimination and number-field arithmetic. The paper's proof explains the actual effective algorithm rather than giving an efficiency claim. No GitHub files have been modified.
