# Source and assumption manifest

Read through the GitHub connector on December 3, 2026. Root: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems . The survey was selective: the directory listings, top-level index, web catalog and relevant package sources were inspected, not every statement in the 1.85 MB results index or the entire web tree.

## Consulted repository paths

Paths below are relative to `https://github.com/VladimirReshetnikov/ProveIt/blob/main/`.

| Path | Role |
|---|---|
| `docs/theorems/README.md` (blob `a374425f83fd7c6d09a6801251ec96fa0ae5bcd5`) | Screened matrix/tensor package titles, including current Dec 3 results |
| `docs/theorems/RESULTS.md` (blob `84e8a9c91d6dca5320af3f62f9dd019a2f9bbdec`) | Beginning of extracted theorem collection inspected; not completely read |
| `docs/theorems/web/README.md` (blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`) | Web catalog structure and source snapshots |
| `docs/theorems/web/hexagon_complexity_catalog.tex` (blob `ae5b0eff3dfa8c66ec0da52249b22a640444242e`) | Screened matrix, sign-rank, and tensor complexity entries |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.1-euclidean-geometry-in-the-asymptotic.md` (blob `f6a58c284d1bd7de5a938ce2659547c8286bfc15`) | Geometric tensor-price framework |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md` | Square exponent and tensor-rank context |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md` | Exact rectangular exponent declaration and proof links |
| `docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/107.3-staggered-extraction-for-exact-matrix.md` (blob `02475db28e0e417389a00fb36a02f1c3499c5cd0`) | Earlier matrix-multiplication algorithm context; not used as the exact exponent premise |
| `docs/theorems/packages/theoretical-computer-science/affine_defect_matrix_functions/paper.tex` and `README.md`, `SOURCES.md` | Main predecessor; mixed jets, chart-specific rank sketches, stated global derandomization gap |
| `docs/theorems/packages/theoretical-computer-science/low_rank_product_research/paper.tex` | Wronskian rank condenser and integer specialization |
| `docs/theorems/packages/theoretical-computer-science/projective_signrank_2026-12-02/paper.tex` | Alternative research direction screened, not used |
| `docs/theorems/packages/theoretical-computer-science/signrank_extension_fields_2026-12-02/README.md` | Alternative direction screened, not used |
| `docs/theorems/packages/theoretical-computer-science/spectral_complexity_2026-12-03/README.md` | Distinguishes scalar spectral statistics on variable sparse matrices from dense fixed-orbit evaluation |

## Numerical premise

The sole nonstandard imported numerical theorem is `OAI.LinearAlgebra.SpectralBooks.rectangular_exponent`, in the OpenAI/math snapshot `3344da59991ed94f9ba711217b29c1d760badfa6`.

- Comparator: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean#L121-L131
- Implementation: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean
- Catalog family: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its

For sorted weights `x >= y >= z`, it states `ω = x+y+max((x+y)z-xy,0)^2/(4xyz)` with zero correction at `z=0`. The requested assumption is applied explicitly. The equivalence to the ordinary rectangular exponent and the universal finite-size reduction do not need the formula. The comparator and implementation were linked by the inspected catalog; no independent Lean build or audit of this upstream theorem was attempted.

## Targeted external literature search

Queries concerned arithmetic complexity of rational matrix functions on fixed spectral orbits, simple-spectrum matrix multiplication reductions, and orthogonal conjugation with divided differences. The relevant results located were:

- *Minimizing the arithmetic and communication complexity of Jacobi’s method for eigenvalues and singular values: part one—serial algorithms*, November 5, 2026, DOI https://doi.org/10.1093/imanum/drag104, Appendix A. This gives eigenproblem reductions, including a nonsymmetric block-triangular reduction, not the affine-defect dense spectral-function classification.
- *Pseudospectral Shattering, the Sign Function, and Diagonalization in Nearly Matrix Multiplication Time*, Foundations of Computational Mathematics 23 (2023), DOI https://doi.org/10.1007/s10208-022-09577-5. Approximate diagonalization, distinct output and model.
- James Demmel, *An arithmetic complexity lower bound for computing rational functions, with applications to structured and sparse linear algebra*, UCB/EECS-2018-82, https://www2.eecs.berkeley.edu/Pubs/TechRpts/2018/EECS-2018-82.html . Different restricted computation model; not a dependency.

No identical theorem was identified in the sources inspected. The search is not a comprehensive priority determination. No source PDF was analyzed; the catalog text and webpage abstracts/excerpts were used.
