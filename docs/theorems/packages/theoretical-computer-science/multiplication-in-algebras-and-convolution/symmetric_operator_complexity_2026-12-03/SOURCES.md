# Source and novelty audit

## GitHub access

The GitHub connector was used to list both requested directories and fetch their indices, and inspect selected relevant packages and external theorem statements. The main index described 377 packages and 2,532 theorem/proposition/corollary statements at retrieval time; the web index described the external source catalog. These were selective inspections, not a complete reading of every package. Blob IDs are recorded for the principal catalog files actually retrieved.

| Repository path (main) | Git blob SHA | Use |
|---|---|---|
| `docs/theorems/README.md` | `9262836e52c706bd959515b942f8ee5b40c441bd` | Package index, overlap screen |
| `docs/theorems/RESULTS.md` | `c062880da6e78d6036a9350419e2f96db8e3dc74` | Selected statement index screening |
| `docs/theorems/web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Web catalog and snapshots |
| `docs/theorems/web/hexagon_complexity_catalog.tex` | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` | Selective complexity-result screening |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/README.md` | `92b6cf9ab0e5bd915d630024d9efd9eb649a71a1` | Family index |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.1-euclidean-geometry-in-the-asymptotic.md` | `f6a58c284d1bd7de5a938ce2659547c8286bfc15` | Spectral framework |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md` | `03bd503e376165221cec01f6d41f6672a0232268` | Main accepted theorem |

[ProveIt catalog root](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems); [web subdirectory](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web).

## Accepted premise

OpenAI family 379.6, *The matrix multiplication exponent is nine fourths*, 24 November 2026, Theorem `thm:square` and Corollary `cor:tight`: the formal square matrix-multiplication exponent is 9/4 over every field; the asymptotic rank of its size-b tensor is b^(9/4). The source also gives a simultaneous maximizing spectral point for the square tensors (`cor:extremal-price`).

- [Pinned upstream manuscript source](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026)
- [Statement in ProveIt](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md)

The paper proves its new transform and its consequences in terms of the general exponent omega_F using classical spectral duality, then substitutes the accepted value. The new numerical premise was not independently certified or rebuilt in Lean. No external assumptions about rectangular exponents or graph tensors are needed.

## Related packages actually screened

The README of `packages/theoretical-computer-science/tensor-rank-and-tensor-conversion/asymptotic_sum_formula` already gives the split semisimple rank formula; we explicitly credit this rather than claiming it as new. Other inspected README files include `graph_tensor_rigidity`, `multipartite_tensor_rank_research`, `tripartite_conversion`, `sharp_kronecker_rank_law`, `tensor_three_cluster_research`, `heterogeneous_matrix_batches`, `permuted_tensor_rank_research_2026-12-03`, `tree_tensor_activation`, `fast-matrix-algorithms/matrix_sketch_rank_2026-12-03`, and the multiplication-in-algebras-and-convolution packages `characteristic_convolution`, `nonabelian_convolution_complexity`, and `budgeted_tensor_sum_quiver_complexity_2026-12-03`. GitHub code searches for Schur algebra, permutation invariance, and symmetrized Pauli were also attempted. They returned mixed matches; absence of a result in these searches is not proof of novelty.

## Literature and differentiation of contributions

- E. R. Anschuetz, A. Bauer, B. T. Kiani and S. Lloyd, *Efficient classical algorithms for simulating symmetric quantum systems*, Quantum 7, 1189 (2023), [DOI](https://doi.org/10.22331/q-2023-11-28-1189), [abstract](https://quantum-journal.org/papers/q-2023-11-28-1189/). Existing polynomial-time conversion to Schur blocks and use of those blocks for simulation is credited. The present work gives a specific near-linear-in-compressed-dimension exact arithmetic transform for qubits and a matching exponent conditional on the imported theorem. No claim is made about the best numerical or bit-complexity runtime of the 2023 algorithm, or about establishing priority for the transform.
- Classical Schur–Weyl duality and the Weyl dimension formula (Green; Fulton–Harris), Strassen's asymptotic spectrum (1988), and Baur–Strassen differentiation (1983) are standard inputs. The proof of the two-dimensional decomposition is explicit and independent of Schur–Weyl as a black box.
- [NIST DLMF 5.14.5](https://dlmf.nist.gov/5.14.E5): the Laguerre–Selberg integral evaluates the leading rank constant. The Riemann-sum asymptotic and gamma product are applications of these classical facts.

Searches were targeted; no exhaustive historical priority check or independent peer review is claimed. The strongest candidate for novelty is the explicit weightwise Newton factorization and the resulting exact exponent in the natural coordinates, not the classical block decomposition or the square exponent itself.
