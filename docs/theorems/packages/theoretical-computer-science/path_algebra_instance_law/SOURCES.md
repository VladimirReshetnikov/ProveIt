# Source and dependency manifest

The GitHub connector was used to list and read both the requested `docs/theorems` and `docs/theorems/web` directories on `main`. These were targeted reads, not an exhaustive examination of every paper. Blob hashes below identify the retrieved versions; the linked source paths may subsequently change. The accepted upstream commit is pinned by the web catalog.

## Primary inputs

Repository: `VladimirReshetnikov/ProveIt`.

| Path | Retrieved Git blob SHA | Role |
|---|---|---|
| `docs/theorems/README.md` | `383fb84b722c9f7e72cb7bb46520b70d803d9509` | root inventory; identifies predecessor and related packages |
| `docs/theorems/web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | web catalog layout and pinned OpenAI commit |
| `docs/theorems/web/hexagon_complexity_catalog.tex` | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` | heading-level survey for related complexity work |
| `docs/theorems/packages/theoretical-computer-science/path_algebra_complexity_2026-12-02/paper.tex` | `9b7b4f2a6081e10eb08876a339c1163aa067b296` | predecessor, structural/compiler sections and worst-case result; explicitly leaves per-instance lower bound open |
| `docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/README.md` | `e28c0c9cb08a7fac5651e87661f94bc1ba0544a0` | statement and dependency inventory |
| `docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/paper/paper.tex` | `7fab5eef0c437e5b5d4e0fdb051f63b4f440f40c` | input R and Theorems 1.1–1.3 (support formula, asymptotic rank of direct sum) |
| `docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/README.md` | `af6e1b356b16e71df4f48c36dcfad0907cc6c7a7` | family index |
| `docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/lean.md` | `220829f364c2ef0ddac333f1f611fa5f50fc1535` | exact formal division-free rectangular exponent claim and comparator links |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/README.md` | `92b6cf9ab0e5bd915d630024d9efd9eb649a71a1` | family index |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md` | `03bd503e376165221cec01f6d41f6672a0232268` | square exponent, finite ranks, background |

Main links:

- [Predecessor paper](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/path_algebra_complexity_2026-12-02/paper.tex).
- [Asymptotic sum paper](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/paper/paper.tex).
- [Web item 107 formalization scope](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/lean.md).
- [Pinned upstream comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean#L121-L131).
- [Web item 379.6](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md).

The only new nonclassical premises are the exact rectangular circuit exponent, its finite-shape asymptotic-rank formulation (input R in the sum paper), and the dependent exact direct-sum formula. The forward compiler is reproduced with proof. The reversal, uniform finite-grid comparison, compact certificate, and hourglass bounds are derived in the new manuscript. No Lean rebuild was performed.

## Selection and prior-art scope

Other package READMEs inspected included four-cycle research, Gaussian convolution latency, mass-budget counting, degree-constrained forests, block Holant, persistent sparse products, and dynamic pseudoinverse results. The path algebra result was selected because its explicit local profile was explicitly stated as only an upper bound; the new argument supplies a converse against arbitrary arithmetic circuits.

A targeted public web search for acyclic path-algebra multiplication complexity, fast matrix multiplication and tensor rank returned general background, including *Asymptotic Rank Speedup Theorems, Revisited* (Alman and Li, CCC 2026, https://arxiv.org/abs/2605.21738), and *Partition Rank and Algebraic Circuit Lower Bounds* (ESA 2026, https://doi.org/10.4230/LIPIcs.ESA.2026.63). They are not dependencies of the new proof. No comprehensive literature or repository-wide duplication search was conducted. No publication-priority or independent breakthrough claim is made.
