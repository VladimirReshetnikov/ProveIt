# Sources and novelty scope

Inspected via GitHub on 2026-12-03:

- [docs/theorems/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md) (blob `2be7fed86049642565e6cf6de3edf3e0537fade4`): package index and descriptions.
- [docs/theorems/RESULTS.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/RESULTS.md) (blob `589b7d2213a9dbc2666c6f8ceb1c19c9a7eff5ed`): matrix-related excerpts screened.
- [docs/theorems/web/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md) (blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`) and [OpenAI index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/README.md), plus matrix entries of the Hexagon catalogs (`hexagon_catalog.tex`, `hexagon_complexity_catalog.tex`).
- [Exact rectangular exponent, web family 107](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/lean.md), blob `220829f364c2ef0ddac333f1f611fa5f50fc1535`; upstream [scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/107.md). Assumed as stipulated; Lean build not replayed.
- [The Exact Complexity of Low-Rank Matrix Products](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/low_rank_product_research/paper.tex), blob `28f73b191375b02a4053d3173ac3993efda5d6e6`. Theorem 1 and square-chain corollary; rank-revealing elimination, Wronskian specialization, and lower-bound extraction read. Imported as premise P.
- [Rank-error verification](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/rank_error_verification/paper.tex) and [folded correction](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/folded_rank_correction/paper.tex): read statements/model; these use ordinary low residual rank, not displacement rank.
- [Sparse chain complexity](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/sparse_chain_complexity/paper.tex): read abstract/main statements; different output-sparsity promise.
- [Asymptotic sum formula imported input](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/IMPORTED_INPUT.md): rectangular theorem scope.
- [Scalar hardness at low displacement rank](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/cauchy_displacement_research_2026-12-02/README.md): nearby Dec 2 research. It assumes an explicit generator of a Cauchy-like matrix and gives the n r^(5/4) scale. The present implicit input theorem is not a restatement of this result.

External targeted searches for implicit product low displacement rank, structured recovery from matrix-vector products, and fast structured determinant/inversion:

- Bostan, Jeannerod, Mouilleron, Schost, 2017, [doi:10.1137/16M1062855](https://doi.org/10.1137/16M1062855), [arXiv:1703.03734](https://arxiv.org/abs/1703.03734). Classical structured matrix application bound is the extra imported theorem for determinant/inverse upper bounds.
- Pernet, Signargout, Karpman, Villard, 2021, [arXiv:2104.02497](https://arxiv.org/abs/2104.02497). Section 2.1, Proposition 2.1, explicitly gives the needed Toeplitz-like structured-times-dense application complexity, citing Bostan et al. The new commutator recursion is proved directly, so no generic-rank-profile assumption is imported.
- Halikias, Townsend, [doi:10.1002/nla.2531](https://doi.org/10.1002/nla.2531), structured recovery from matrix-vector products, a related input model.
- Khichane, Neiger, [arXiv:2603.02425](https://arxiv.org/abs/2603.02425), deterministic structured solvers and nullspace bases with generators.

This targeted review does not certify worldwide novelty. The distinct contribution is the exact cost of *implicit*, arbitrarily cancelling dense-factor inputs under a displacement-rank promise, along with the conditioned SPD lower embedding and determinant/inverse readout. The standard displacement representation and structured application algorithms are not claimed as novel.
