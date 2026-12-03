# Source manifest and scope

Retrieved December 2, 2026 using the GitHub connector. Main-branch files were read by path; identifiers below are individual Git blobs, not an assertion of one atomic repository snapshot.

## Result strengthened

- [Limited-independence determinant package](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/limited_independence_determinants), `paper.tex` blob `796aa820c6e814c10f813d260ad3e69939a3627c`. Theorem `thm:main` (dimension N=rn, k=r−1, matching polynomial), Proposition `prop:threshold` (N-wise sufficiency, N−1 counterexample), and `thm:bit` (exact and high-precision hardness). The independent-block tractability theorem here identifies why the original model does not give the stronger endpoint lower bound. The new sampler representation is more general.
- [Rank-two annealed determinant package](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/rank_two_annealed_determinant), `paper.tex` blob `ffe7dd85a146957c71eee3849f6c72aa44a33bac`: background and alternative candidate.

## Accepted imported theorem (H)

- [Web OpenAI family 379.3, Circuit lower bounds for Hamiltonian cycle and the permanent](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.3-circuit-lower-bounds-for-hamiltonian.md), blob `a96dc83692307ec16a3f01b75e42f55440d3d06b`. Theorem `thm:main` and Corollary `cor:sparse-support`. Read directly from the catalog; lower bound accepted at the user's instruction. The web catalog identifies the upstream snapshot as `3344da59991ed94f9ba711217b29c1d760badfa6` and gives the [theorem source](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/intro.tex#L22-L32) and [sparse support source](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/comparison.tex#L298-L307).
- L. G. Valiant, *The complexity of computing the permanent*, Theoretical Computer Science 8 (1979), 189–201, [DOI](https://doi.org/10.1016/0304-3975(79)90044-6). The classical binary permanent #P-completeness result is used for the unconditional bit reduction, not (H).

## Survey and alternatives

- [Main theorem index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `2be7fed86049642565e6cf6de3edf3e0537fade4` (347 packages as described by the index at inspection).
- [Web catalog README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`.
- [OpenAI theoretical computer science index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/README.md).
- [Boolean incidence improvement](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/boolean_incidence_improvement), `paper.tex` blob `2b282573c708d67958b39ff35131a059e7e9bbcd`, and its `verify.py`. Considered alternative support decompositions; no new bound in this topic is asserted.
- [Power-frequency gaps](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/number-theory/power_frequency_gaps_2026-12-02), `paper.tex` blob `83978414e67ff7f2108c823966cc6a3734c8f332` (abstract and main statements).

The selected results are directly grounded in the repository; neither an exhaustive full-text survey of every package nor worldwide novelty certification was performed. No repository changes were made. The proof is human-readable; there is no formal Lean artifact.
