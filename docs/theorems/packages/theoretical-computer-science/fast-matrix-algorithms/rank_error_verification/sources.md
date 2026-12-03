# Source and dependency audit

Accessed through GitHub on December 2, 2026. Paths relative to `https://github.com/VladimirReshetnikov/ProveIt/blob/main/` unless specified. Blob SHAs record the content observed during retrieval; no repository edits were performed.

| Path | Observed Git blob SHA | Use |
|---|---|---|
| docs/theorems/README.md | 8f820fb48438c9e80448bdfcbb9217a6b89bcfe3 | Top-level catalog, theoretical computer science package titles |
| docs/theorems/web/README.md | 7c6887e3d6f9ab18c41c51a935a7d66ac425dd01 | Web catalog structure and snapshots |
| docs/theorems/web/openai/theoretical-computer-science/README.md | 40b5c60b1e36e1288be84d5cc0bc0a0b2b353067 | Complexity-family index |
| docs/theorems/web/hexagon_complexity_catalog.tex | ae5b0eff3dfa8c66ec0da52249b22a640444242e | Section and targeted keyword screen |
| docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/lean.md | 220829f364c2ef0ddac333f1f611fa5f50fc1535 | Input R: exact rectangular arithmetic exponent |
| docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md | 03bd503e376165221cec01f6d41f6672a0232268 | Square result and distinction from rectangular statement |
| docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/README.md | e28c0c9cb08a7fac5651e87661f94bc1ba0544a0 | Input S; rank interpretation and related results |
| docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/IMPORTED_INPUT.md | 865e21c6b69304f76ec3eb959a2cc038e9f12c7e | Input R, rank form and formal model |
| docs/theorems/packages/theoretical-computer-science/low_rank_product_research/README.md | f2852517d926ecb0f6f33df8655194cbc15fcd36 | Prior low-rank output work, not invoked |
| docs/theorems/packages/theoretical-computer-science/sparse_chain_complexity/README.md | 44da9dfe91eac163356560a1a0b0038a97d24784 | Prior sparse output work, not invoked |
| docs/theorems/packages/theoretical-computer-science/scalar_matrix_complexity_2026-12-01/README.md | c8b80ec62be872c1bf17bb5fe1a5a5555171d215 | Prior banded/scalar and direct-sum restriction framework |

The web catalog identifies upstream OpenAI snapshot `3344da59991ed94f9ba711217b29c1d760badfa6`. See https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/107.md and https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean for its linked formalization scope and claimed proof source. The exact rectangular claim, rather than merely the printed square theorem, is required. The scope note and package statement were read; no upstream Lean build was attempted. The direct-sum input is the identical-shape case of Theorem 1.2 of the local asymptotic-sum package (also implied by the classical spectral maximum formula). The manuscript explicitly states all imported mathematical hypotheses.

## Targeted external screen

- Forbes and Shpilka, *On Identity Testing of Tensors, Low-rank Recovery and Compressed Sensing*, STOC 2012, https://arxiv.org/abs/1111.0663. Classical detector and rank-metric recovery foundations. Do not claim novelty for folded polynomial syndrome or code construction.
- Forbes and Guruswami, *Dimension Expanders via Rank Condensers*, RANDOM 2015, https://www.ias.edu/sites/default/files/math/csdm/14-15/ForbesGur.pdf, Proposition B.11 (identified via indexed excerpt). The folded code and dimension (n-r)(m-r) are already known.
- Bennett et al., *Matrix Multiplication Verification Using Coding Theory*, APPROX/RANDOM 2024, https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2024.42. Deterministic verification with entry-sparse residuals, not the rank promise. Abstract inspected.
- Chen, *Deterministic Verification and Computation of Real Matrix Products Have the Same Arithmetic Exponent*, 25 November 2026, https://arxiv.org/abs/2611.34814. Unrestricted real arithmetic verification lower bound, not used here. Abstract inspected.
- Baur and Strassen, *The Complexity of Partial Derivatives*, TCS 22 (1983), 317–330. Standard reverse-mode arithmetic differentiation, proved directly in the manuscript for the operations needed.

Searches used terms including matrix multiplication verification low rank difference, rank-metric code, folded Wronskian, and deterministic verification arithmetic lower bound. The inspected titles, abstracts, scope notes and local package descriptions do not establish the particular implicit folded-syndrome cost law. The inspected sources are not a complete search of all catalog manuscripts or the world's literature. The contribution proposed as new is the banded evaluation cost, its exact arithmetic lower bound for this syndrome and scalar, and the resulting rank-promise verification upper bound and phase curve. No claim that all verifiers must attain the syndrome exponent.
