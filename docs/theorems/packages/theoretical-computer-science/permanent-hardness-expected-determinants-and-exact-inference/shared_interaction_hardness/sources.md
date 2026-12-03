# Source and novelty audit

## ProveIt directories inspected

- [Main theorem directory](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems): listing and README (blob `e267cb937628c8aeea5787f01951ef03966578b8`). The December 3 index reports 377 packages and 2,531 theorem/proposition/corollary entries; these counts describe the source, not independent validation. Package titles were screened, not all proofs read.
- [Web catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web): listing and README, with December 1 vendor snapshot, plus OpenAI theoretical computer science and combinatorics family listings. The following entries were read or inspected as candidates: 378.1 (ETH), 379.2 (graph state sums), 120.1 (matching), 176.1 (Kahn–Kalai). Only 379.2 is needed for this paper.
- [Family 379.2](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.2-paths-trees-and-grids-separate-valiants.md), blob `2a9892c2a96e19ef6355a1b252d84e1f770716a6`.
- [Spin hierarchy package](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/permanent-hardness-expected-determinants-and-exact-inference/spin_hierarchy_research_2026-12-02): README blob `5ed07a65b07a4c141d5fe62befe330fb22d42a43`; source `paper.tex` blob `8ee3adb86f1949552033c6aff93046a3cb8acd16`, first 112 lines consulted. This package uses a fixed binary interaction with variable vertex fields; the present result instead uses unit fields everywhere and one variable interaction on the plain square grid (or one-leaf decorated rectangular grid in characteristic two).

## Precise mathematical input

OpenAI, *Paths, trees and grids separate Valiant's hierarchy*, November 24, 2026, pinned commit `3344da59991ed94f9ba711217b29c1d760badfa6`:

- [build/grid.tex](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/build/grid.tex): theorem `thm:grid`, read with its proof, which explicitly gives uniform lower bound for r^2 <= (log q)^(1/3).
- [build/models.tex](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/build/models.tex): arithmetic model and degree-component border-size convention.

Only the imported lower bound is assumed. No independent proof replay or Lean verification of it was undertaken. All other mathematical estimates in the paper have proofs in the manuscript.

## Literature screening (selective)

- Komarath, Pandey, Rahul (ICALP 2022): [Monotone Arithmetic Complexity of Graph Homomorphism Polynomials](https://doi.org/10.4230/LIPIcs.ICALP.2022.83). Includes colored-homomorphism extraction ideas and exact monotone exponents. Tag extraction per se is not claimed novel.
- Bhargav, Chen, Curticapean, Dwivedi (MFCS 2025): [Monotone Bounded-Depth Complexity of Homomorphism Polynomials](https://doi.org/10.4230/LIPIcs.MFCS.2025.19).
- Dwivedi, Pago, Seppelt (STOC 2026): [Lower Bounds in Algebraic Complexity via Symmetry and Homomorphism Polynomials](https://arxiv.org/abs/2601.09343). Studies symmetric circuit models and conditional classifications.

The contribution here is a quantified transfer to the shared-interaction input model, including the prescribed-diagonal stochastic positive-definite domain and a fourth-order approximation law on that same promise. The search was not an exhaustive priority audit. A genuinely novel world-first result is not certified.
