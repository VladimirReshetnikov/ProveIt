# Smooth Near-Euclidean Bodies with Robust Exponential Semidefinite Complexity

Research note dated December 2, 2026. The two main theorems extend the ProveIt theorem catalog, accepting the indicated imported results as hypotheses.

## Files

- `paper.tex` — complete LaTeX manuscript, including theorem statements, proofs, dependencies, limitations, and further questions.
- `paper.pdf` — compiled eight-page manuscript.
- `verify.py` — standard-library-only finite exact verification of cap geometry, matching slacks, integrated Chebyshev coefficients, and binary-weight matching gadgets.
- `verification.json` — output of the executed checker.
- `SOURCES.md` — source and scope record.

## Results

For even n, D = binom(n,2)+1 and rational 0 < eta <= 1/2, put h = eta^2 and Delta = h/(256 n ceil(sqrt(n))). Both constructed bodies lie between the unit Euclidean ball and its (1+h) dilation, and have analytic, everywhere positively curved boundaries. Assuming the shifted PSD-rank input, any compact convex body within Hausdorff distance Delta/2 requires SDP lift order at least 2^(c n)-D-2. For fixed h, the best lift order is 2^Theta(n) = 2^Theta(sqrt(D)) at that tolerance. The algebraic body has an exact finite lift of the same order and a rational defining polynomial of degree O_h(D^(7/8)). The analytic body has randomized polynomial-time weak membership under the counting input (time polynomial in reciprocal accuracy, not its logarithm).

## Reproduction

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
python3 verify.py
```

The finite checks passed for 2,505 rational parameter cases, 497,784 matching/cut incidences, 31 Chebyshev degrees, 71 single-edge gadgets and three weighted graph instances. They do not constitute a formal proof or independently establish the imported theorems. No Lean formalization is included. The manuscript distinguishes Hausdorff closeness from curvature closeness and exact from approximate lifts; no claim of global literature priority is made.
