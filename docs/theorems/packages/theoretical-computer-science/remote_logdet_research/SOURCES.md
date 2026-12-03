# Source and novelty audit — 2 December 2026

## Repository access

The GitHub connector was used to list both `docs/theorems` and `docs/theorems/web` on the `main` branch of `VladimirReshetnikov/ProveIt`. Files were retrieved through the connector and their returned blob hashes are recorded below. This was a targeted theorem-catalog review, not a recursive proof verification of all 307 packages or all 375 OpenAI families. The root README reports those counts at the inspected snapshot. The repository explicitly describes these as not yet checked or formalized by ProveIt. The user directed us to assume the claimed results correct.

| File (relative to `docs/theorems/`) | Git blob SHA | Use |
|---|---|---|
| `README.md` | `41cf162efb52bcd1da054634aa3538b260762a34` | Catalog overview and theoretical CS package index (133 packages). |
| `RESULTS.md` | `9e790c9fc6873c7d5533a4d90f9667a2d92dc672` | Targeted keyword screening of result statements; not a complete reading. |
| `web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Coverage and pinned vendor sources. |
| `web/hexagon_complexity_catalog.tex` | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` | Reviewed headings for all 30 main entries, and details of selected arithmetic and complexity results. |
| `web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md` | `03bd503e376165221cec01f6d41f6672a0232268` | Source of exact square exponent and asymptotic rank. |
| `web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md` | `c2802f8ff071abfd34153f02e615880af1e6e360` | Comparator and Lean proof links for exact exponents; proof not replayed. |
| `packages/theoretical-computer-science/asymptotic_sum_formula/README.md` | `e28c0c9cb08a7fac5651e87661f94bc1ba0544a0` | Theorem 1.2, direct sums of MM tensors. |
| `packages/theoretical-computer-science/asymptotic_sum_formula/IMPORTED_INPUT.md` | `865e21c6b69304f76ec3eb959a2cc038e9f12c7e` | Exact exponent model and provenance. |
| `packages/theoretical-computer-science/scalar_matrix_complexity_2026-12-01/README.md` | `c8b80ec62be872c1bf17bb5fe1a5a5555171d215` | Related scalar third-jet transfer. |
| `packages/theoretical-computer-science/sharp_matrix_powering_laws/README.md` | `a58a5c665d7f32f228218e7328334a5b7cf23763` | Related matrix-powering complexity. |
| `packages/theoretical-computer-science/optimal_matrix_powering/README.md` | `ef83efa1e7399b2b4d18d2bf8241545df5ac9c25` | Prior joint arithmetic exponent for dense matrix powering. |

The source repository for family 379.6 is pinned by the catalog to `openai/math` commit `3344da59991ed94f9ba711217b29c1d760badfa6`. Relevant links:

- [Family 379 in ProveIt](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its)
- [Exact-exponent comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean)
- [Catalogued exact-exponent Lean proof location](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean)
- [Exact asymptotic sum package](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula)

Other screened web sources included Anthropic's fine-grained-algorithms and uniform k-CNF counting statement files and OpenAI families 107, 378 and 380. Candidate projects about dense counting, finite-field arithmetic, tensor contraction and matrix algorithms were screened through the catalog and selected package READMEs; none are assumptions of the paper. The rectangular exponent is not needed. The exact sum theorem is used only for identical square tensors; the same lower bound follows from the spectral point in 379.6 or the classical asymptotic sum inequality applied with the accepted square exponent.

## External sources and search scope

Focused web searches used combinations of `coefficient`, `log determinant`, `matrix polynomial`, `arithmetic complexity`, `lower bound`, `Bostan Mori`, and `polynomial matrix determinant`. Relevant known ingredients:

- G. Labahn, V. Neiger, W. Zhou, *Fast, deterministic computation of the Hermite normal form and determinant of a polynomial matrix*, J. Complexity 42 (2017), 44–71, [arXiv:1607.04176](https://arxiv.org/abs/1607.04176). The abstract gives the deterministic soft-O(n^omega ceil(s)) bound with row/column degree parameter s. Here s<=h and det P(0)=1.
- A. Bostan, R. Mori, *A simple and fast algorithm for computing the N-th term of a linearly recurrent sequence*, SOSA 2021, 118–132, [arXiv:2008.08822](https://arxiv.org/abs/2008.08822), [DOI](https://doi.org/10.1137/1.9781611976496.14). The coefficient-extraction recurrence is proved in the report.
- W. Baur, V. Strassen, *The complexity of partial derivatives*, TCS 22 (1983), 317–330. Reverse differentiation plus the isolated-solution Bézout method is classical; the report supplies its needed rational-circuit formulation.
- Bürgisser, Clausen, Shokrollahi, *Algebraic Complexity Theory*, 1997, standard border/asymptotic rank relationship.

The focused search did not establish an existing matching joint theorem for a single coefficient of a general polynomial matrix. It also did not establish worldwide priority. We did not inspect or replay the source PDFs; the repository source statement text and external paper abstracts sufficed for the stated inputs. The new mathematical work is the periodic coefficient restriction, exact gradient degree, and combined optimal law; the upper bound combines existing algorithms. The special case d=1 overlaps conceptually with the earlier matrix powering and scalar-moment results, but uses a single trace rather than the dense output and is not the main claim.

## Dependency ledger

- Matrix term: family 379.6 and the identical-shape asymptotic sum lower bound; all jet/interpolation restrictions proved here.
- Remote index term: independent of catalogued results; finite map and generic degree proved using classical algebraic geometry.
- Upper bound: exact square exponent plus polynomial-matrix determinant and rational coefficient extraction.
- Numerical phase law: combines the above.

No repository files modified. No claim of Lean checking, external peer review, bit-complexity optimality, or a practical implementation of the fast matrix algorithms.
