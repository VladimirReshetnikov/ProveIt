# Sources inspected

Accessed via the GitHub connector on 2026-12-03, branch `main`.

- [Top-level catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems) — README blob `2be7fed86049642565e6cf6de3edf3e0537fade4`; RESULTS.md blob `589b7d2213a9dbc2666c6f8ceb1c19c9a7eff5ed`. Surveyed matrix- and tensor-related index entries and selected theorem statements.
- [Web catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web) — README blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`. Inspected the OpenAI, Anthropic and AxiomMath directory listings; inspected the OpenAI index for matrix and tensor entries.
- [OpenAI 379 index](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its), README blob `92b6cf9ab0e5bd915d630024d9efd9eb649a71a1`.
- [OpenAI 379.1 extracted theorem statements](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.1-euclidean-geometry-in-the-asymptotic.md), blob `f6a58c284d1bd7de5a938ce2659547c8286bfc15`. Source commit for the original OpenAI preprint: `3344da59991ed94f9ba711217b29c1d760badfa6`.
- [Circumradius law, full LaTeX](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/circumradius_law_2026-12-02/paper.tex), blob `223aba2f746aef99f0d0ab2d8c41d0b7de795c0b`. Primary motivation and precise open question: immediately following Proposition `prop:orders`, the paper reports planar numerical searches and asks whether the three-cluster lower bound is the full odd-order Euclidean optimum.

## Dependencies

- OpenAI 379.1: `thm:main`, compatibility, shared-label/wire prices, and the seminorm property of the selected homogeneous distance-invariant price system. Also `thm:extension`, `thm:geometry` and closure as mediated through the circumradius-law paper.
- Circumradius law: `thm:generic` (maximal price equals Fermat–Weber cost asymptotically), `thm:extremal` (exact three-site formula), `prop:rank` (rank, border rank and direct-sum consequences), `prop:orders` (previous general-dimensional upper bound and three-cluster lower bound).
- New reasoning: equal-width convex decomposition; exact weighted planar formula and integer optimization; simultaneous ternary witness reduction; decomposable hull obstruction; DP and FPTAS.

A targeted public literature search for Fermat–Weber/mean-width and planar perimeter inequalities was performed. It did not establish priority or a comprehensive absence of earlier versions. The cited source's open question is resolved in its planar restriction only.
