# Source audit (3 December 2026)

The requested repositories were inspected through the GitHub connector. This is a focused review, not a read of all 200 local CS packages or every imported paper.

| Source | Inspected item / purpose |
|---|---|
| [ProveIt theorem index](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems) | README `f899b9363c19f6536bd95c0d1d66e40dbb6a55f9`; CS sections, including matrix algorithms and persistent products. |
| [Web catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web) | README `7c6887e3d6f9ab18c41c51a95a7d66ac425dd01`; directory inventory, Anthropic fine-grained results, OpenAI CS directory, matrix-multiplication subdirectory inventory, selected sections of Hexagon complexity catalog (`ae5b0eff3dfa8c66ec0da52249b22a640444242e`). |
| [AF-F12/14/15 statements](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md) | Blob `d7324932a038d53bf3eb03702dede6b15c693127`. The imported thin-product entry-query theorem is the sole numerical premise of the main result. |
| [Alman–Vassilevska Williams, arXiv:2610.06783v1](https://arxiv.org/html/2610.06783v1) | HTML, especially Theorems 24 and 30 and Corollary 26; checked the static oracle assumptions and its distinction between preprocessing and query. |
| [Persistent sparse products](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/persistent_triangle_research) | `paper.tex`, blob `1692636e81854ec0bdc317f1c8acbf4ff18827d6`. Read main statements and fixed-history adaptive query scope to avoid repeating the offline result. |
| [Rectangular matrix exponents](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/exact_rectangular_matrix_exponents) | Read main imported exponent statement and consequences. Context only; no exact-exponent assumption needed for BranchGram. |
| [Durable7](https://github.com/VladimirReshetnikov/Durable7) | README `a8e25464f331843ffff78c4a2b03df86ef592d43` and proposal inventory. Inspiration: immutable versions, fixed-length vectors, differential indexes, ancestry structures, and persistent-replay pitfalls. No source was changed. |
| [Kopelowitz–Pettie–Porat](https://arxiv.org/abs/1407.6755), [Kopelowitz–Vassilevska Williams](https://doi.org/10.4230/LIPIcs.ICALP.2020.74) | Related dynamic set intersection and static preprocessing tradeoffs. The model and output differ from exact signed historical dot products. |

The paper proves the online compiler, not the imported thin-product theorem. The speed comparison is an output-size separation for explicit Gram-table integration and a tradeoff against specified scan/checkpoint algorithms. It is not an exhaustive novelty certificate or lower bound for arbitrary data structures.
