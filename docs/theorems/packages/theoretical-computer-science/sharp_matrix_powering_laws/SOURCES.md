# Source audit and provenance

Retrieved via the GitHub connector from `VladimirReshetnikov/ProveIt`, ref `main`, on 2 December 2026. Blob SHA identifies the retrieved content where recorded; the external OpenAI source is pinned by the catalog.

| Inspected source | Blob SHA / role |
|---|---|
| [Local theorem index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md) | `8f820fb48438c9e80448bdfcbb9217a6b89bcfe3`; thematic survey of existing results |
| [Web catalog README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md) | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`; scope and source pins |
| [Hexagon complexity catalog TeX](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/hexagon_complexity_catalog.tex) | `ae5b0eff3dfa8c66ec0da52249b22a640444242e`; title, scope and headings inspected |
| [OpenAI TCS index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/README.md) | `40b5c60b1e36e1288be84d5cc0bc0a0b2b353067`; candidate directions |
| [OpenAI family 107 formalization scope](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/lean.md) | `220829f364c2ef0ddac333f1f611fa5f50fc1535`; exact rectangular formula, sole nonclassical premise |
| [OpenAI family 379.6](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md) | `03bd503e376165221cec01f6d41f6672a0232268`; selected introductory statements on matrix multiplication |
| [Local asymptotic sum formula](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/README.md) | `e28c0c9cb08a7fac5651e87661f94bc1ba0544a0`; equivalent integer-dimension asymptotic rank formulation |
| [Heterogeneous matrix batches](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/heterogeneous_matrix_batches/README.md) | overlap check; concerns asymptotic direct sums rather than matrix powering |
| [Anthropic fine-grained algorithms](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md) | `d7324932a038d53bf3eb03702dede6b15c693127`; selected candidate statements; not used |
| [Anthropic counting](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md) | `5c346ed84c9aad974741786ddb47d6bb79bf68f1`; not used |
| [Anthropic arithmetic lower bounds](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/arithmetic-circuit-lower-bounds/statements.md) | `9fe17b4108f523032e234f928483f233a8d5b1f3`; not used |

The OpenAI catalog pins `openai/math` at `3344da59991ed94f9ba711217b29c1d760badfa6`. Relevant upstream declaration: [rectangular_exponent](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean#L121-L131). The paper uses the claimed result as a premise and does not assert a fresh Lean build. Other inspected web families included 109, 139, 142, 378, and 379.4–379.5, as candidate directions. The large RESULTS.md and every package were not read exhaustively; several other candidate package READMEs were unavailable at the attempted paths.

## Classical literature

- Neiger, Pernet, Villard, *Computing Krylov iterates in the time of matrix multiplication*, ISSAC 2024, [arXiv:2402.07345](https://arxiv.org/abs/2402.07345). Corollary 5.2: deterministic Frobenius transformation and matrix powering complexity; the upper algorithm for ordinary dense powering is established there.
- Baur, Strassen, *The complexity of partial derivatives*, TCS 22 (1983), 317–330, [DOI](https://doi.org/10.1016/0304-3975(83)90110-X). Classical degree method and power-sum complexity. This paper gives a direct isolated-solutions argument for the required separate powers.
- Cantor, Kaltofen, *On fast multiplication of polynomials over arbitrary algebras*, Acta Informatica 28 (1991), 693–701; von zur Gathen, Gerhard, *Modern Computer Algebra*, 3rd ed. (2013). Polynomial operations used in the core algorithm.

The external search targeted low-rank matrix powering complexity, Frobenius normal forms and degree lower bounds. It did not establish an exhaustive novelty claim. The asymptotic laws here are deductions under the stipulated premise rather than independently validated breakthrough claims.
