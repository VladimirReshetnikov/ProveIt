# Source and novelty audit

Accessed via the GitHub connector on December 1, 2026. Scope: the root theorem index and the web theorem index, followed by the complexity-relevant catalog entries and selected packages. The very large RESULTS.md and all 730 web statement files were not individually read in full.

## Dependencies

1. **Input R:** [rank_interaction_counting/main.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/rank_interaction_counting/main.tex), fetched blob SHA `3423122e62bd1606bdf20d3245bcff151a7347c2`, theorem `thm:main`, bounds on `B` and core reduction. It uses the Anthropic clique-contraction input. The needed corollary for bounded domain sizes and arbitrary topology is derived explicitly in the new paper. Used for the faster exact weighted histogram.
2. **Input S:** [web family 378.1](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/378-disproof-of-the-exponential-time/378.1-the-exponential-time-hypothesis-is-false.md). [Pinned upstream theorem statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex#L73-L85). Used for deterministic bit-complexity and polynomial workspace under dense hard CNF constraints.
3. [Anthropic AF-E01--02](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md), upstream pinned commit `487d55985d80f85f6b749248c513ec43eae38336`. Read for comparison; the uniform counting time is not treated as a polynomial-space guarantee. Input R already incorporates the clique theorem.
4. Batson, Spielman, Srivastava, [Twice-Ramanujan Sparsifiers](https://doi.org/10.1137/090772873), classical algorithm. A rational-grid variant and full proof are provided, not imported as a bit-model black box.

## Other catalog material inspected

- [Root index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob SHA `1d1dd3f43f3dd16e3708324c0b211eb3775eec6e`.
- [Web index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob SHA `985b403abcdc6749a166aefe6a974b19fb85d911` (vendor/category coverage and snapshot commits).
- OpenAI web theoretical-computer-science index; families 107 (matrix multiplication), 378 (ETH) and 379 (tensor geometry/circuit bounds).
- Anthropic fine-grained algorithms, arithmetic circuit lower bounds and exact k-CNF counting statement files.
- Package overviews for `ai_theorem_consequences_2026-12-01`, `ai_math_research_extensions_2026-12-01`, `model_checking_tropical_shapley_apsp_2026-12-01`, `pit-from-permanent-hardness`, `quantum_energy_density_2026-12-01`, `rank_interaction_counting`, `sparse_lowrank_exact_research`, `sparse_lowrank_hamiltonian`, `degree_constrained_forests`, and `logarithmic_girth_hardcore_circuits`.
- No AxiomMath number-theory theorem is used. No claim is made to verify all statements or to have exhausted the catalog.

## Related-work search (not an exhaustive priority study)

- [The Exponential-Time Hypothesis and the Relative Complexity of Optimization and Logical Reasoning Problems](https://victorlagerkvist.github.io/assets/pdf/tcs2021.pdf#page=34), p. 34: earlier conditional implication from sparse Max-Cut subexponential algorithms to approximation of general Max-Cut via BSS. Do not claim this implication as new.
- Deep Bhattacharjee, [Subexponential Weighted Counting and Exact Optimisation](https://hub.valency.io/works/W_k8mwz4m8_v1), October 29, 2026 (hexagon:2610.00594v1): abstract and exposed theorem summary give exact sparse optimization, bounded-degree Ising/Potts density of states, and exact Max-Cut on certain dense graphs. This is not a claim that every result in that manuscript was examined.
- Pelleg and Živný, [Additive Sparsification of CSPs](https://arxiv.org/abs/2106.14757), ESA 2021 / TALG 2023: fixed-arity additive sparsification of CSPs, with degree-volume error and unweighted setting. Relevant to possible higher-arity extension; no deterministic weighted generalization of their construction is assumed here.
- Basu, Kothari, Meka, Tudose, [Optimal Sparsifiers for Abelian Cayley Graphs](https://arxiv.org/abs/2607.08261), v2 November 2026: optimal-size code sparsifiers, construction randomized polynomial in ambient group size, not in code dimension.
- [Bansal, Svensson, Trevisan](https://arxiv.org/abs/1905.01495), 2019: related additive graph/hypergraph sparsification. Classical relative cut-sparsification lower bounds are also known. The elementary lower-bound proof here explicitly assumes only total-weight additive error for the complete graph and is not presented as a certified historical first.

The source search found the qualitative fixed-error Max-Cut implication and exact sparse histogram results, so those are explicitly excluded from standalone novelty claims. The potential contribution is the combination of deterministic quantitative vanishing-error guarantees, general signed rational quadratic objectives, dense fixed-width feasibility constraints with polynomial space, exact all-cardinality surrogate histograms, and the matching-order support obstruction. A comprehensive literature review and independent mathematical review remain necessary.
