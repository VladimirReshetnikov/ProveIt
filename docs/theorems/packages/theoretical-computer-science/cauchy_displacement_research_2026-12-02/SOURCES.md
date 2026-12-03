# Sources and provenance

Inspected through the GitHub connector, main branch, December 2, 2026. Blob SHA identifiers are Git object identifiers as returned by the connector. The source theorem is accepted for this research task, not asserted to have been independently verified.

## Catalog navigation

- [Main theorem index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `566daa5246aaf4f1ff387c0f98e6260feab3d0ea`.
- [Web catalog index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`.
- [Hexagon complexity catalog source](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/hexagon_complexity_catalog.tex), blob `ae5b0eff3dfa8c66ec0da52249b22a640444242e`.
- [OpenAI family 379](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its).

## Adopted mathematical input

- [Catalog entry 379.6](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md), blob `03bd503e376165221cec01f6d41f6672a0232268`. Uses theorem `thm:square` and corollaries `cor:tight`, `cor:extremal-price`. The upstream source is [pinned here](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026). The proof needs only the square exponent, not the stronger exact rectangular formula.
- [Exact asymptotic sum formula package](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula). README blob `e28c0c9cb08a7fac5651e87661f94bc1ba0544a0`; imported input blob `865e21c6b69304f76ec3eb959a2cc038e9f12c7e`. Explains direct-sum spectral approach and distinction between square and rectangular inputs.

## Nearest internal precedents (README contents inspected)

- [One scalar retains matrix-multiplication cost](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/scalar_matrix_complexity_2026-12-01), README blob `c8b80ec62be872c1bf17bb5fe1a5a5555171d215`. Contains the analogous banded scalar lower bound, Gram law and jet proof. Banded sparsity and displacement structure are different promises; the new proof needs a collision degeneration to obtain the direct-sum embedding at fixed displacement width.
- [Sharp complexity classification of rational matrix invariants](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/trace_invariant_complexity), README blob `954c9d86ff26f2fe71125619ac43a6f6082be39e`. Fixed trace words on unrestricted/symmetric matrices.
- [One coefficient is as hard as the entire determinant series](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/determinant_coefficient_complexity), README blob `132e549b59872dbc5b4bdfd3b4f3a24dbafbfa9e`. Formal polynomial-series model.

## Classical and external sources

- A. Bostan, C.-P. Jeannerod, C. Mouilleron, E. Schost, On matrices with displacement structure: generalized operators and faster algorithms, SIAM J. Matrix Anal. Appl. 38 (2017), 733–775, [DOI](https://doi.org/10.1137/16M1062855), [arXiv](https://arxiv.org/abs/1703.03734). Theorems 1.1 and 5.1 supply the balanced batched structured multiplication upper bound. The theorem page was also visually inspected. No randomized inverse algorithm is needed for our generic formal upper bound.
- A. Schönhage, Partial and total matrix multiplication, SIAM J. Comput. 10 (1981), 434–455. Classical asymptotic sum inequality for direct sums of matrix-multiplication tensors in border rank.
- S. Khichane, V. Neiger, Matrices with displacement structure: a deterministic approach for linear systems and nullspace bases, [arXiv:2603.02425](https://arxiv.org/abs/2603.02425), 2026. Context on deterministic upper algorithms only, not a proof dependency.

The catalog is very large. This was a targeted comparison of the index and relevant package descriptions, not a complete line-by-line read of every manuscript. No exhaustive worldwide priority search was performed. The proposed contribution is the matching displacement-rank lower bound, particularly for single scalar outputs and fixed separated nodes; the classical upper algorithms, Taylor extraction, and asymptotic sum inequality are not new.
