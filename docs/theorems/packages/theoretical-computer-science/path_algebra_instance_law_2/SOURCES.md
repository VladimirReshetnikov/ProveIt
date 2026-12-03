# Source audit

Read through GitHub on December 2, 2026. Blob identifiers refer to returned GitHub file content, not to a claimed checkout of the entire repo. The main and web catalogs were inspected selectively, not all thousands of theorem statements.

## Main repository

- [docs/theorems/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `383fb84b722c9f7e72cb7bb46520b70d803d9509`: package index, including theoretical computer science and combinatorics.
- [path_algebra_complexity_2026-12-02/paper.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/path_algebra_complexity_2026-12-02/paper.tex), blob `9b7b4f2a6081e10eb08876a339c1163aa067b296`: direct predecessor. Sections on heavy chains, ordered triple rectangles, coordinate ledgers, and the finer profile explicitly provide the upper bound but not a per-instance lower bound. The present work keeps that original block list and adds the colored restriction.
- [asymptotic_sum_formula/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/README.md), blob `e28c0c9cb08a7fac5651e87661f94bc1ba0544a0`: Theorem 1.2 (exact spectral maximum for heterogeneous rectangular sums), Input R (rectangular asymptotic rank). Treated as stipulated, not independently verified.

## Web catalog

- [docs/theorems/web/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`: vendor tree, snapshot and Hexagon catalog index. Also inspected Anthropic and AxiomMath vendor indexes and the OpenAI theoretical computer science and combinatorics category indexes.
- [OpenAI 107 Lean scope](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/lean.md), blob `220829f364c2ef0ddac333f1f611fa5f50fc1535`: exact formal rectangular exponent statement over every field, including the square value 9/4. The earlier headline upper-bound manuscripts alone do not assert this full formula.
- [OpenAI 379 index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/README.md), blob `92b6cf9ab0e5bd915d630024d9efd9eb649a71a1`.
- [OpenAI 379.6](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md), blob `03bd503e376165221cec01f6d41f6672a0232268`: geometric context of the claimed exact exponent. The web catalog points to upstream commit `3344da59991ed94f9ba711217b29c1d760badfa6`, notably [MatrixExponent.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean). No Lean build was performed.

## Classical inputs and novelty screen

- V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 384 (1988), 102–152. The maximum-over-spectral-points characterization supplies monotonicity, subadditivity for direct sums, and the exact identical-summand scaling. The heterogeneous sum is not generally additive.
- W. Baur and V. Strassen, *The complexity of partial derivatives*, Theoretical Computer Science 22 (1983), 317–330. The formal reverse-mode scalar-to-vector transfer is also explained in the paper.
- [Asymptotic Rank Speedup Theorems, Revisited](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.36/LIPIcs.CCC.2026.36.html) (CCC 2026), background on tensor rank and direct-sum notation.
- [Polynomial identities for quivers via incidence algebras](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/blms.70369), related terminology but a different problem (polynomial identities).

A targeted search for path-algebra multiplication tensor rank / arithmetic complexity did not turn up the colored direct-sum instance law. The search is not comprehensive, and the proof has not been externally refereed or formally verified. The new deductions do not assume that the numerical catalogued rectangular claim is established in the broader literature. No repository writes were performed.
