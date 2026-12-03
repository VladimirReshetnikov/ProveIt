# The second jump at a rational point

Research manuscript, 1 December 2026. Start with `paper.pdf` (11 pages). `paper.tex` is the complete source.

## Principal results

- An unconditional effective transformation from a supplied Diophantine presentation of a nonnegative rational set S to a degree-eight smooth geometrically integral affine hypersurface, with a known integral point p and real locus an arbitrarily nearly round strictly convex analytic sphere. For any supplied positive rational lambda, its nonzero rational-point distances from p are exactly 2/sqrt(1+lambda^2+s^2), s in S. Every point other than p is non-isolated, and every nonempty S gives infinitely many rational points.
- Conditional on the claimed Diophantine definition of Z in Q by Bhargava–Burungale, non-isolation at p and perfectness of the rational-point closure are Pi^0_2-complete, while existence of an isolated rational point is Sigma^0_2-complete, in a fixed ambient dimension. All instances in the hardness reduction have infinitely many rational points and the same known integral point.
- Under the same input, the possible capped optimal isolation radii are precisely the right-c.e. reals in [0,2]. A single octic has an explicitly isolated integral point with an optimal isolation radius of Turing degree 0' and known isolation ball of radius one.
- The weaker first-jump undecidability already follows from the web catalog's OpenAI family 004 without using integer definability.

The geometric proof is independent of the new arithmetic claims. The arithmetic premises are stated explicitly, not independently verified. The numerical universal dimension is not computed, and no new Lean proof is claimed. Historical novelty is a candidate relative to the specifically inspected works and targeted literature search, not a certified priority claim. No GitHub files were modified.

## Reproduce

Python 3.10+ with SymPy 1.14.0:

```sh
python -m pip install -r requirements.txt
python verify.py
python compiler.py example_finite_chart.json --direct-chart --output /tmp/finite.json
python compiler.py example_unbounded_chart.json --direct-chart --output /tmp/unbounded.json
python compiler.py example_compact.json --candidate-only --output /tmp/compact.json
```

The two direct-chart examples certify all three exact compressed complex-Jacobian branches. The finite direct chart has precisely two rational chart solutions and the pole; the unbounded direct chart has rational points accumulating at the pole. These are diagnostics of the stereographic and elliptic-gate stage, not both instances of the full compact-chart promise. The full 19-variable compact candidate realizes s=2, lambda=3/2, and exact squared distance 16/29, with explicit nearby rational lifts. Its complex smoothness was **not** certified in this session. The `--candidate-only` switch deliberately skips that expensive search. The code's default mode (omit `--candidate-only`) tests successive scales exactly until a smooth one is found, whose termination is proved in the paper. It may require substantial computation. The compiler expects the input's first variable to be the projected coordinate, with a supplied promise that its rational projection is nonnegative. It is not a rational-solvability or promise-recognition algorithm. Input polynomials are represented by lists of `[integer coefficient, exponent vector]`; the zero polynomial is `[]`.

The JSON outputs give the factorized octic, the integral pole, the homogenized residuals, the exact scale, and certificate status. `verification.json` records exact symbolic identity, rational substitutions, distance computations, and branch unit-ideal tests. The proof, rather than the finite checks, establishes the general result. A diagnostic latitude-chart smoothness run was also attempted but exceeded its 18-second test budget; no certificate from that run is included.

Rebuild the PDF:

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The supplied PDF was compiled and visually checked. Its final log had no overfull-box or reference warnings.
