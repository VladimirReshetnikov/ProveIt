# Source and assumption manifest

Retrieved through GitHub on December 3, 2026. All repository results were accepted as premises where used, as requested. Only the rectangular arithmetic exponent is a nonstandard logical dependency; the sketch, collinearity, and jet proofs are given in the manuscript.

## Catalog scope

Base: https://github.com/VladimirReshetnikov/ProveIt/blob/main/

| Consulted path | Retrieved blob SHA | Use |
|---|---|---|
| `docs/theorems/README.md` | `2be7fed86049642565e6cf6de3edf3e0537fade4` | Root index (347 packages; 2,380 listed statements), screened matrix-related titles |
| `docs/theorems/RESULTS.md` | `589b7d2213a9dbc2666c6f8ceb1c19c9a7eff5ed` | Retrieved beginning of long results list; not completely inspected |
| `docs/theorems/web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Web catalog scope, upstream pins |
| `docs/theorems/web/openai/README.md` | `e84ae7fcba24a0c52f416bd52dd1fcea0909170d` | Family screen |
| `docs/theorems/web/hexagon_complexity_catalog.tex` | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` | Matrix/tensor complexity entries |
| `docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/README.md` | `af6e1b356b16e71df4f48c36dcfad0907cc6c7a7` | Matrix multiplication synopsis |
| `docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/lean.md` | `220829f364c2ef0ddac333f1f611fa5f50fc1535` | Exact theorem links |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/README.md` | `92b6cf9ab0e5bd915d630024d9efd9eb649a71a1` | Tensor geometry synopsis |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md` | `03bd503e376165221cec01f6d41f6672a0232268` | Selected source statements |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md` | `c2802f8ff071abfd34153f02e615880af1e6e360` | Exact theorem links |
| `docs/theorems/packages/theoretical-computer-science/low_rank_product_research/README.md` | `f2852517d926ecb0f6f33df8655194cbc15fcd36` | Related rank-adaptive method |
| `docs/theorems/packages/theoretical-computer-science/low_rank_product_research/paper.tex` | `28f73b191375b02a4053d3173ac3993efda5d6e6` | Inspected algorithm, rank condenser, arithmetic model |
| `docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/README.md` | `e28c0c9cb08a7fac5651e87661f94bc1ba0544a0` | Numerical exponent context |
| `docs/theorems/packages/theoretical-computer-science/sharp_matrix_powering_laws/README.md` | `a58a5c665d7f32f228218e7328334a5b7cf23763` | Related complexity law with low-rank factors |
| `docs/theorems/packages/theoretical-computer-science/spectral_permanent_research/README.md` | `ad8a2a11c9b569db6df5dbcee91dd6ccfb032b45` | Fixed-spectrum motivation |
| `docs/theorems/packages/theoretical-computer-science/trace_invariant_complexity/README.md` | `954c9d86ff26f2fe71125619ac43a6f6082be39e` | Distinguishes dense output from scalar trace |
| `docs/theorems/packages/theoretical-computer-science/stationary_variance_complexity_2026-12-02/README.md` | `f2cc24173ac2b854cef8a0e7d22ffd47bb7863d6` | Related fixed scalar complexity; different input promise |

Other title/readme screening included rank-two expected determinants, limited independence, cycle-rank path statistics, determinant partitions, heterogeneous batches, and random symmetric sign-matrix singularity. Some detailed package paths returned 404 (e.g. the spectral permanent no-exceptions README and sparse Gaussian README at the attempted paths); no statement from those unavailable files is used. The survey is selective, not an exhaustive read of all packages or vendors.

## Exact imported statement

OpenAI/math commit `3344da59991ed94f9ba711217b29c1d760badfa6`:

- [Comparator definitions and statement, MatrixExponent.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean), blob `3dad39587df3a08b3904bf258eae27b863553e4b`.
- [Implementation, ExactExponent.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean), blob `c0a1bc6519c86e87e9672b3cdf7b8e766acd3a37`.

The declaration `OAI.LinearAlgebra.SpectralBooks.rectangular_exponent` states the formal arithmetic exponent for rectangular matrix multiplication over every field. For sorted nonnegative weights x >= y >= z it equals x+y + max((x+y)z-xy,0)^2/(4xyz), with zero correction when z=0. The comparator defines formal correctness as a polynomial identity and the admissible exponent using every positive slack and rounded dimensions. The comparator uses `sorry`; the linked implementation contains explicit proof terms. Neither was independently compiled or checked here. Only the stated result for the real field is used numerically. The equivalence to the true rectangular exponent is proved without importing its numerical value.

## External novelty screen

Searches: “arithmetic complexity matrix function fixed spectrum orthogonal orbit matrix multiplication spectral projectors lower bound three eigenvalues”; “matrix multiplication reduction matrix inversion prescribed eigenvalues three distinct eigenvalues arithmetic complexity spectral projector”; “low rank matrix product randomized exact rank factorization matrix polynomial sketch fixed eigenvalues arithmetic complexity”.

- [Minimizing the arithmetic and communication complexity of Jacobi’s method for eigenvalues and singular values: part one—serial algorithms](https://doi.org/10.1093/imanum/drag104), 2026, Appendix A: eigenvector reductions, not fixed-spectrum dense spectral functions.
- [Pseudospectral Shattering, the Sign Function, and Diagonalization in Nearly Matrix Multiplication Time](https://doi.org/10.1007/s10208-022-09577-5), 2023: approximate diagonalization, different model and output.
- [Fast randomized numerical rank estimation for numerically low-rank matrices](https://doi.org/10.1016/j.laa.2024.01.001), 2024: related sketching context, not a logical dependency.

No identical classification was located in the inspected sources; this limited search does not certify priority. No source PDF was required; the source catalog's text and Lean files were used.
