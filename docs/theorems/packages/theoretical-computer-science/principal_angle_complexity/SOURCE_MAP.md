# Source and dependency map

## ProveIt review

Both `docs/theorems` and `docs/theorems/web` directory listings were retrieved via GitHub on 3 December 2026. The main README and consequential-results TeX index were screened for matrix-related results. The web README and OpenAI family index were inspected; the relevant families 107 (matrix multiplication) and 379 (tensor geometry and complexity) were located. Targeted code searches for `principal angles`, `Grassmannian`, and `orthonormal frames` did not reveal the same complexity classification. This was a targeted inspection, not an exhaustive reading of all 730 web manuscripts or all local packages.

The following source paths are relative to https://github.com/VladimirReshetnikov/ProveIt/blob/main/. Git blob SHA identifies the actual retrieved file version (not a Git commit). The web catalog identifies OpenAI/math source commit `3344da59991ed94f9ba711217b29c1d760badfa6`.

| Retrieved path | Git blob SHA | Use |
|---|---|---|
| [docs/theorems/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md) | `2be7fed86049642565e6cf6de3edf3e0537fade4` | Index and overlap screen |
| [docs/theorems/web/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md) | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Catalog organization, scope notes |
| [docs/theorems/proveit_consequential_results.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/proveit_consequential_results.tex) | `8f89e5fe43d43304005b49fb100c017b1e54eee7` | Selected matrix complexity and scalar statistic profiles |
| [web family 107, Lean scope](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/lean.md) | `220829f364c2ef0ddac333f1f611fa5f50fc1535` | Exact rectangular exponent (assumed) |
| [web family 107.1](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/107.1-an-upper-bound-of-9-4-for-the-matrix.md) | `a724fc011f4ff461bb242f47c2955148c99787ce` | Earlier upper bound, not sufficient for the new lower bound |
| [web family 379.6](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md) | `03bd503e376165221cec01f6d41f6672a0232268` | Square exponent and finite border-rank lower bound (assumed) |
| [asymptotic_sum_formula/IMPORTED_INPUT.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/IMPORTED_INPUT.md) | `865e21c6b69304f76ec3eb959a2cc038e9f12c7e` | Equivalence with finite-size asymptotic-rank formula |
| [asymptotic_sum_formula/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/README.md) | `e28c0c9cb08a7fac5651e87661f94bc1ba0544a0` | Rectangular formula and its domain |
| [scalar_matrix_complexity_2026-12-01/paper.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/scalar_matrix_complexity_2026-12-01/paper.tex) | `560b02c2697e52d3198f070d85a9840be20add58` | Smooth mixed-jet lower-bound inspiration; rectangular Gram statistics on unconstrained matrices |
| [trace_invariant_complexity/paper.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/trace_invariant_complexity/paper.tex) | `21811066bb0a5eefef01ef2bcaede270b9fc2e7b` | Rational invariant classification and triangle coefficients on affine spaces |

## Exact assumption

For x≥y≥z>0, the claimed all-field exact rectangular exponent is

`Omega(x,y,z) = x+y+max(0,(x+y)z-xy)^2/(4xyz)`.

Use the continuous extension on coordinate planes. The local asymptotic sum formula package records the equivalent finite-size formula `log R~(T_{i,j,k})=Omega(log i,log j,log k)` and proves the equivalence by recursion and padding. The numerical lower bound uses the complex asymptotic rank, while the upper bound uses real formal arithmetic circuits. We use the claims under the user's explicit hypothesis, without asserting that they have been independently verified or that the comparator statement file by itself is a checked proof.

Primary upstream scope: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/107.md

Primary upstream exact-square manuscript: https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026

## Public literature screen

Public searches on principal angles, orthogonal projectors, Grassmannian arithmetic complexity and matrix multiplication lower bounds found the classical principal-angle algorithm and related rank facts, but did not return this exact classification. Relevant classical reference: Å. Björck and G. H. Golub, *Numerical Methods for Computing Angles Between Linear Subspaces*, Math. Comp. 27 (1973), 579–594, https://doi.org/10.1090/S0025-5718-1973-0348991-3. Their result identifies singular values of a cross-Gram matrix with principal cosines; it is not the exact scalar promised-manifold lower bound proved here. See also Baur–Strassen (1983) on derivative complexity and Alman–Li, https://arxiv.org/abs/2605.21738, for the standard asymptotic/border-rank relation. The paper gives a self-contained proof of the rank inequality and of the mixed-jet gate bound.

**Priority qualification:** a targeted search cannot prove absence of a theorem in the literature. The candidate contribution is the promise-preserving pair of witness constructions and the complete representation-dependent classification; a broader literature review and independent review are still desirable.
