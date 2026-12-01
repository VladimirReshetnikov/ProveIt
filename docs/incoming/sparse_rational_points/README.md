# Parsimonious smoothification of rational Diophantine problems

Research note, 30 November 2026.

## Contents

- `paper.tex`, `paper.pdf`: complete mathematical argument, bibliography, and limitations.
- `compiler.py`: dependency-free Python 3 compiler from an integer polynomial to a sparse multi-affine quadratic system.
- `verify.py`, `verification.txt`: executed finite regression tests. These are not a formal proof or a general rational-point decision procedure.
- `examples/`: sample input polynomials, compiled equation lists and known rational lifts.

## Reproduction

Run these commands from the extracted directory:

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
python3 verify.py
python3 compiler.py examples/two_points_input.json /tmp/compiled.json
```

Each equation in the JSON output is a list of terms `[coefficient, [variables]]`, with an empty variable list for a constant. The equation is the sum of its terms equal to zero. Gate metadata permits exact graph evaluation. All unknowns range over Q; this is not an integer feasibility problem.

For the rational-zero example `f=x(x-1)`, the construction has exactly two rational points, whose full coordinate lists are supplied. The example `f=x^2-2` has no rational points and yet is locally soluble over every completion, as proved in the manuscript. The constant examples also test that no degenerate input breaks geometric integrality.

## Dependency and scope

The geometric compiler is independent of the recent arithmetic results. The undecidability and Turing-degree conclusions use the assumed correctness of the October 6, 2026 OpenAI rational Hilbert tenth manuscript, especially its Section 7, blob `457cbe90ef58f2f324f334a9b7f2906e5eb8938f`. The other two requested repository catalogues were examined but are not necessary hypotheses. The note establishes a point-bijective reduction to smooth geometrically integral affine complete intersections with locally surjective projections and sparse equations. Prior priority for this exact conjunction is not established; related smooth-projective transfers are credited. No new independent proof of rational H10, Lean verification, fixed-dimension undecidability, or Brauer-Manin claim is made.
