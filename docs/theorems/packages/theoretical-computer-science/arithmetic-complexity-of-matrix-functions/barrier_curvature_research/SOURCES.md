# Sources and scope audit

Repository inspected through the GitHub connector on 2 December 2026. Both the primary and `web` directories were listed and their README indexes read; the complexity sections and selected related entries were inspected. This was a targeted review, not a complete reading of the 1.6 MB RESULTS.md file or all 730 web manuscripts. No repository was modified.

## Imported theorem (the only nonclassical hypothesis)

Input R: the exact formal rectangular arithmetic exponent over the reals, with positive exponent slack. For sorted nonnegative weights x >= y >= z, it is

    Omega(x,y,z) = x+y + max(0,(x+y)z-xy)^2/(4xyz),

with the correction zero when z=0. The source statement defines the cost of division-free scalar arithmetic programs and uses rounded dimensions. The comparator is a statement file; its `sorry` placeholders are not independently verified proofs. The catalogue lists linked proof sources. As requested, the result is adopted as a hypothesis, not certified here.

- [Pinned comparator, lines 80–131](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean#L80-L131)
- [Pinned manuscript directory](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026)
- [ProveIt main index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `41cf162efb52bcd1da054634aa3538b260762a34`
- [ProveIt web index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`
- [Web complexity survey (LaTeX)](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/hexagon_complexity_catalog.tex), blob `ae5b0eff3dfa8c66ec0da52249b22a640444242e`
- [OpenAI 379 README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/README.md), blob `92b6cf9ab0e5bd915d630024d9efd9eb649a71a1`
- [OpenAI 379 Lean index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md), blob `c2802f8ff071abfd34153f02e615880af1e6e360`
- [OpenAI 107 README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/README.md), blob `af6e1b356b16e71df4f48c36dcfad0907cc6c7a7`
- [Anthropic AF-E01](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md), blob `5c346ed84c9aad974741786ddb47d6bb79bf68f1`, inspected but not used.

## Related catalog work

- [Exact asymptotic sum formula](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/README.md): exact exponent and spectral duality, used to cross-check the shape formula. The direct sum theorem is not an additional dependency.
- [One scalar retains matrix-multiplication cost](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/scalar_matrix_complexity_2026-12-01/README.md), blob `c8b80ec62be872c1bf17bb5fe1a5a5555171d215`: explicitly already proves the quartic Gram energy exponent for a fixed Euclidean Gram factor, including local smooth lower bounds. Do not count that result as novel here. The present manuscript includes an alternative elementary anchor-gradient proof and extends the variable metric case and fixed higher moments. The primary new lower bound is the variable-slack trace embedding and its transfer by interpolation, not the original Gram result.
- The main index also lists scalar attention, matrix powering, sparse Gaussian normalization, and dynamic linear algebra packages. These were screened by title; no claim of exhaustive overlap checking is made.

## External prior art

- [Jiang, Kathuria, Lee, Padmanabhan, Song, A Faster Interior Point Method for Semidefinite Programming (FOCS 2020)](https://arxiv.org/abs/2009.10217). The batched Hessian construction is prior art, not a new algorithmic primitive. See [the thesis exposition, equations (3.7)–(3.8)](https://digicoll.lib.berkeley.edu/record/281012/files/EECS-2023-292.pdf#page=44) for the same two rectangular products. The retrieved text was used only to establish prior-art context.
- [Song and Zhang, A Matrix Lee-Sidford Barrier and Faster Semidefinite Programming (2026)](https://arxiv.org/abs/2611.30757): different approximate/amortized task, not contradicted by this work.
- Baur and Strassen, The complexity of partial derivatives, TCS 22 (1983), 317–330: classical reverse differentiation. The particular free-affine multiplication count and jet simulation are proved in the paper.

## Proof boundaries

The results are conditional consequences of Input R. No global priority claim, independent upstream certification, Lean verification, bit-cost bound, comparison-tree bound, or approximation lower bound. Exact lower bounds concern bounded-arity fixed smooth circuits, not arbitrary branching algorithms. The open input domain includes independently varying slack and directions; preprocessed/fixed directions are not covered. Higher moments use fixed k. All additional lemmas and reductions are proved in the manuscript.
