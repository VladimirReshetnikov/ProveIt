# Source and dependency audit

Inspected 2026-12-03 through the GitHub connector, default branch `main`. The user instructed us to accept the catalog claims. The targeted source survey is not an exhaustive review of the thousands of catalogued results or a guarantee of priority.

## Repository inventory and adopted inputs

All paths below are in https://github.com/VladimirReshetnikov/ProveIt/ .

| Path (relative to repository root) | Inspected blob or tree SHA | Role |
|---|---|---|
| `docs/theorems/README.md` | `2be7fed86049642565e6cf6de3edf3e0537fade4` | Main package index (matrix-related entries screened) |
| `docs/theorems/RESULTS.md` | `589b7d2213a9dbc2666c6f8ceb1c19c9a7eff5ed` | Main statement catalog, targeted excerpts |
| `docs/theorems/web/` | `e27806087e67ba55a1b37d50b25b917fe235c1f9` | Recursive directory inventory, not truncated |
| `docs/theorems/web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Vendor inventory and snapshot scope |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md` | `03bd503e376165221cec01f6d41f6672a0232268` | Square exponent 9/4 (Input M) |
| `docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/lean.md` | `220829f364c2ef0ddac333f1f611fa5f50fc1535` | Exact rectangular theorem scope (Input M) |
| `docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/IMPORTED_INPUT.md` | `865e21c6b69304f76ec3eb959a2cc038e9f12c7e` | Exact sorted-weight formula and precise formal model (Input M) |
| `docs/theorems/packages/theoretical-computer-science/cauchy_displacement_research_2026-12-02/paper.tex` | `4cff2ae875824622828165764901fe25411155b0` | Theorem 1.1, items 2–3; inverse trace and scalar application lower bounds (Input L) |

The [OpenAI source snapshot](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6) is pinned in the web catalog. The [family 107 scope note](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/107.md) and [matrix exponent comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean) are distinguished: the latter statement file includes placeholders, and is not presented here as itself a completed verified proof.

Input M is the exact formal rectangular exponent, not merely a square exponent upper bound. For sorted x>=y>=z>0 it is x+y+max(0,(x+y)z-xy)^2/(4xyz). In the dense lower bound, the square-root threshold follows from this full equality. Input L depends on the square exponent 9/4; the new lower-bound reductions do not invoke its proof mechanism beyond the stated results.

## Other inspected ProveIt packages

The main README was screened across its theoretical computer science section (164 packages at inspection); relevant package READMEs or synopses included:

- `cauchy_displacement_research_2026-12-02` (immediate predecessor: determinant, inverse trace, balanced direct application; formal/generic inversion).
- `dynamic_pseudoinverse_results_2026-12-02` (different model: dynamic PSD updates and Laplacians, rank changes).
- `low_rank_product_research`, `sparse_chain_complexity`, `sharp_matrix_powering_laws` (ordinary product rank, output sparsity, powering).
- `scalar_matrix_complexity_2026-12-01`, `barrier_curvature_research`, `trace_invariant_complexity` (scalar complexity, Gram and trace invariants).
- `treewidth_inverse_research_2026-12-02`, `heterogeneous_matrix_batches`, `online_matrix_latency_complexity`, `cycle_rank_path_statistics` (treewidth, direct sums, streaming and mixed products).

The web inventory was inspected recursively by tree names, including the matrix exponent families 107 and 379, and the matrix Lieb–Thirring family 262. This was a selective reading of source material, not a complete read of all files. Two package README lookups (`matrix_speedups_extended` and `matrix_multiplication_obstructions`) returned 404 for the attempted README paths; they were not used as premises. Their entries in the main index were available.

## External results and prior art

1. Sara Khichane, Vincent Neiger, [Matrices with displacement structure: a deterministic approach for linear systems and nullspace bases](https://arxiv.org/abs/2603.02425v2), arXiv:2603.02425v2 (30 October 2026). The PDF text was inspected, with rendered page checks; Theorem 1.1, Algorithm 5.3 and Proposition 5.14 give a deterministic solver for compressed nullspace bases. In the Cauchy-like case each basis column has the form p_i(z_j) z_j^h, 0<=h<t_i, and the polynomial list has length at most s+1 for generator width s. This exact accessible representation, not just an existence/rank theorem, is critical. We use the external preprint as a mathematical input, not as a claim independently verified by this work.
2. C.-P. Jeannerod, C. Pernet, A. Storjohann, [Rank-profile revealing Gaussian elimination and the CUP matrix decomposition](https://www.sciencedirect.com/science/article/pii/S0747717113000631), JSC 56 (2013), 46–68. Standard fast rank revelation and dense inversion.
3. A. Bostan, C.-P. Jeannerod, C. Mouilleron, É. Schost, [On matrices with displacement structure: generalized operators and faster algorithms](https://arxiv.org/abs/1703.03734), SIAM J. Matrix Anal. Appl. 38 (2017), 733–775. Prior superfast structured products and randomized inverse/solve.
4. V. Y. Pan, A. Zheng, [Superfast algorithms for Cauchy-like matrix computations and extensions](https://doi.org/10.1016/S0024-3795(00)00041-0), Linear Algebra Appl. 310 (2000), 83–108. Prior structured factorization and inversion.
5. G. Rodriguez, [Fast solution of Toeplitz- and Cauchy-like least-squares problems](https://doi.org/10.1137/050629148), SIAM J. Matrix Anal. Appl. 28 (2006), 724–748. Augmented systems and full-rank pseudoinverse are prior art.
6. P. Comon, [Structured matrices and inverses](https://citeseerx.ist.psu.edu/document?doi=e13edf2774b69ef931d3cbee1f05704f2e0abf67&repid=rep1&type=pdf), especially Corollary 3.9 and Definition 3.11. Low displacement of generalized inverses is not claimed as a new general theme.

Targeted web searches covered Cauchy-like Moore–Penrose inverses, rank-deficient structured least squares, deterministic displacement solvers, displacement-generator products and fast rank-profile algorithms. The proposed contribution is the explicit all-rank batched compiler with width O(r) and sharp conditional arithmetic complexity in distinct output models. No claim of worldwide priority is made.
