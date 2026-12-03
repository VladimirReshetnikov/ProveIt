# Source and dependency record

Read through the GitHub connector on 2026-12-02. Branch `main` was observed at commit `cef03614e241e0205c55f61a68d3796ca3fdf319`; file blob hashes below were returned by the file fetches. The files were read at `main` rather than at a frozen commit, so use the individual blob hashes for precise identity.

## Direct mathematical inputs

- [ProveIt theorem index](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems) — directory inventory; README blob `8296a0f8ab14969a6409a2b3a0bf412afa739b73`.
- [Web catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web) — README blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`; OpenAI combinatorics family list examined.
- [Family 159 statement](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/combinatorics/159-erdoss-reciprocal-sum-conjecture/159.1-quasipolynomial-bounds-for-arithmetic.md) — blob `8cfb07dd1573df91eaeec90c3467e89af05ad3de`. The quantitative bound is accepted under the user's premise, not independently certified. Original pinned source: [OpenAI Math theorem ap:main](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/00-introduction.tex#L13-L25).
- [Ramsey quantifier gap](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/combinatorics/ramsey_quantifier_gap/paper.tex) — blob `10ebbd07052825ad6ceafd8f6c115786e2b3a2fa`. Its fixed-colouring sparse theorem (label `thm:sparse`) is the direct input to the positive side of the separation. Its adaptive theorem (`thm:adaptive`), weighted separation (`thm:infinite`) and final research question 2 motivate the new construction. The previous adaptive exponent is `2/(3k-4)`.
- [Sparse Szemeredi](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/combinatorics/sparse_szemeredi_research/main.tex) — blob `108e5e376852d4a7701375d43a6a9d9c313fd7a6`. Indirect background for the imported fixed-graph theorem, not an additional premise of the new negative proof.

## Other material screened

Read the abstracts or statement summaries of the mixed Ramsey, Ramsey multiplicity, triforce, sparse canonical Ramsey, fractal Euclidean Ramsey, metric universality, finite core, Helly, recognition, uniform jet bound, and independent rotations packages. In `web/openai/combinatorics`, read family summaries 159–161, 170–172, 189–190 and the family-170.2 and family-172 main statements. The Hexagon catalog LaTeX was searched for relevant terms. This was a targeted review, not an exhaustive review of every manuscript.

## External novelty screening

Searched for independent arithmetic progressions in clique-free graphs on sparse random subsets, triangle-free blocking and adaptive edge colouring. Related classical sources include:

- [Gunderson, Leader, Prömel, Rödl, Independent arithmetic progressions in clique-free graphs on the natural numbers](https://www.cs.umd.edu/~gasarch/TOPICS/vdw/ArithSeqInGraphs.pdf).
- [Conlon, Fox, Sudakov, Independent arithmetic progressions](https://arxiv.org/abs/1901.05084).
- [Basu, Mulrenin, Reiher, Rödl, Sales, Schacht, Ramsey sets which are not canonically Ramsey](https://arxiv.org/abs/2611.41764), 30 November 2026 (related but different question).

This limited screen did not establish priority. The new adaptive proof is independent of all AI-assisted inputs; only the positive, quantitative fixed-graph implications use accepted catalog statements. No external proof was independently verified. No repository files were changed.
