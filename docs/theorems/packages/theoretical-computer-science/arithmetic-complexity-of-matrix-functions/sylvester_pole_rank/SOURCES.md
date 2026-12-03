# Source and dependency audit

## ProveIt inspection

Repository: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems
Branch read: `main`, 3 December 2026. Both the root catalog and its `web` subtree were inspected using the GitHub connector. The listings were returned for the `web/openai`, `web/anthropic`, and `web/axiommath` directories and the matrix-relevant OpenAI theoretical-computer-science, algebra, and functional-analysis categories. This was a targeted review, not an exhaustive reading of all manuscripts.

Key files (Git blob SHA, not commit SHA):

| File, relative to `docs/theorems/` | Blob SHA | Use |
|---|---|---|
| `README.md` | `a374425f83fd7c6d09a6801251ec96fa0ae5bcd5` | Inventory of research packages |
| `RESULTS.md` | `84e8a9c91d6dca5320af3f62f9dd019a2f9bbdec` | Search for prior matrix and tensor theorems and relevant statements |
| `web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Web-catalog layout |
| `web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.1-euclidean-geometry-in-the-asymptotic.md` | `f6a58c284d1bd7de5a938ce2659547c8286bfc15` | Surveyed neighboring spectral-geometry input; not a dependency of the proof |
| `web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md` | `03bd503e376165221cec01f6d41f6672a0232268` | Imported input M: square exponent and finite-size geometric border-rank bound |
| `packages/theoretical-computer-science/asymptotic_sum_formula/paper/paper.tex` | `7fab5eef0c437e5b5d4e0fdb051f63b4f440f40c` | Imported input R: exact rectangular asymptotic-rank formula, Theorem `thm:inputR` |
| `packages/theoretical-computer-science/trace_invariant_complexity/paper.tex` | `21811066bb0a5eefef01ef2bcaede270b9fc2e7b` | Related rational trace hardness, mixed jets, propagation to regular basepoints |
| `packages/theoretical-computer-science/stationary_variance_complexity_2026-12-02/paper.tex` | `f18ce333a1e89784464f7732912ee9f6b6f7dfc6` | Closest precursor; continuous/discrete stationary covariance with the same variable coefficient on both sides |

The related package statements also inspected in `RESULTS.md` include `affine_defect_matrix_functions`, `spectral_moment_hiding_2026-12-03`, `spectral_complexity_2026-12-03`, `scalar_matrix_complexity_2026-12-01`, `cauchy_displacement_research_2026-12-02`, `displacement_rank_law`, `dynamic_pseudoinverse_results_2026-12-02`, and `optimal_matrix_powering`.

The 379.6 upstream source is pinned at the commit in the catalog: https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026

## Scope and novelty boundary

The stationary-variance manuscript already contains a cubic block-walk argument and a full-rank Cauchy kernel for the self-coupled Lyapunov problem. The present note does not claim that cubic jets, Cauchy kernels, Krylov doubling, or Sylvester equations are new. It extends the construction to independent, even fixed, second coefficients, replaces the clock by a cyclic tridiagonal path (no Hadamard-size restriction), obtains the exact finite pole-rank law for arbitrary distinct positive shifts, and establishes the complete attainable rank spectrum under nonzero signed weights. This gives a joint size/shift-count complexity theorem and exact cancellation threshold. The independent-coefficient scalar algorithm uses a univariate modular inverse in the second cyclic polynomial ring rather than forming the full solution.

Targeted external searches for rank-one Sylvester scalar arithmetic lower bounds, exact shifted-system complexity, and resolvent lower bounds were conducted. They located classical numerical and algebraic upper-bound methods, not an identified duplicate of the particular fixed-coefficient/pole-rank/signed-cancellation statements. A full priority search remains outstanding.

Related external sources:

- W. Baur and V. Strassen, *The complexity of partial derivatives*, TCS 22 (1983), 317–330: https://doi.org/10.1016/0304-3975(83)90110-X
- V. Neiger, C. Pernet, G. Villard, *Computing Krylov iterates in the time of matrix multiplication*, arXiv:2402.07345: https://arxiv.org/abs/2402.07345
- *Error bounds for the approximation of matrix functions with rational Krylov methods*: https://doi.org/10.1002/nla.2571
- FLINT, product/remainder tree multipoint evaluation: https://flintlib.org/doc/algorithms/polynomials/subproduct-tree.html

## Dependency status

- **Unconditional transfer:** the jet lemma, cyclic resolvent span, exact mixed coefficient, signed rank spectrum, and algorithmic reductions to general matrix multiplication are proved in the paper. The signed rank spectrum uses only the ordinary rank inequality and Lagrange interpolation.
- **Numerical exponents:** use M (square `omega=9/4`) and R (rectangular formula). They are accepted as premises exactly as requested; the manuscript does not independently verify these source results.
- **Standard upper-bound tools:** division-free arithmetic matrix multiplication at exponent `omega+epsilon`, reverse accumulation/chain rule, FFT polynomial arithmetic over the reals, and the polynomial Euclidean algorithm. The key correctness reductions are detailed in the text.
- **Limitations:** no matching bound for the entire sublinear-pole regime, no bit-complexity or floating-point lower bound, no Lean formalization, no exhaustive proof of novelty. Finite exact tests supplement the mathematical arguments only.
