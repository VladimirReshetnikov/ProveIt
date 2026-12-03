# Sources and dependencies

Retrieved 2 December 2026 via the GitHub connector. Directory listings for both requested directories were inspected:

- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web
- Main `README.md` blob: `41cf162efb52bcd1da054634aa3538b260762a34` (the theoretical computer science section inspected).
- Web `README.md` blob: `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` (vendor coverage, category layout, pinned source snapshots).
- Web `hexagon_complexity_catalog.tex` blob from listing: `ae5b0eff3dfa8c66ec0da52249b22a640444242e`; section headings inspected.
- Web OpenAI theoretical-computer-science README; family 379 README; family 107 README; Anthropic AF-E01 and AF-F01–23 statements; inspected to select a tractable problem. The non-MM statements are not proof dependencies.

## Sole nonclassical mathematical dependency

**MM:** OpenAI family 379.6, `The matrix multiplication exponent is nine fourths`, catalog path:

https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md

Blob `03bd503e376165221cec01f6d41f6672a0232268`. Source pinned by the web catalog at OpenAI commit `3344da59991ed94f9ba711217b29c1d760badfa6`:

https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026

Theorem label `thm:square` and Corollary `cor:tight` assert the upper exponent 9/4 and geometric border rank at least n^(9/4) over every field, respectively. The exact finite-size border lower bound is used, rather than inferring a uniform constant from a mere exponent equality. We accept the source as instructed and do not claim independent verification.

## Closest catalog overlap

- `scalar_matrix_complexity_2026-12-01/README.md`, blob `c8b80ec62be872c1bf17bb5fe1a5a5555171d215`: particular scalar determinant, inverse-trace and quartic Gram expressions, smooth mixed-jet lower bounds, banded and rectangular inputs. It is credited as the closest related source. It is not required for the proof.
- The main index also lists scalar attention, return-probability, stationary variance, low-rank Gaussian, and optimal matrix-powering packages. Their titles were reviewed. Two attempted README paths returned 404; those package contents were not reviewed. No comprehensive reading of every package is claimed.
- The main index and web directory were read selectively; no claim of exhaustive review of the 730 manuscripts or all package contents is made.

## Classical comparison / targeted public literature screen

- Walter Baur and Volker Strassen, *The complexity of partial derivatives*, TCS 22 (1983), 317–330: https://doi.org/10.1016/0304-3975(83)90110-X . Reverse differentiation is classical; a short gate proof is included.
- Claudio Procesi, *The invariant theory of n×n matrices*, Advances in Mathematics 19 (1976), 306–381. Background for trace words, not a dependency.
- Public literature queries included “arithmetic complexity trace polynomials simultaneous conjugation invariant matrix multiplication exponent Baur Strassen trace words,” “complexity evaluating trace polynomial matrix multiplication reduction symmetric matrices traces cubic,” and “stable invariant theory traces words algebraic independence symmetric matrices orthogonal invariant trace word reversal stable range.” These surfaced classical trace-generation and automatic differentiation material but no identical general classification in the inspected results.

The proposed new contribution is the stable essential-word criterion and its complete rational/symmetric/zero-diagonal classification, rather than the scalar-trilinear reduction, known trace-invariant theory, or mixed-jet techniques in isolation. Worldwide publication priority and breakthrough status are not established.
