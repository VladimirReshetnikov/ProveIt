# Source and dependency audit

Read-only repository inspection: December 2, 2026. The user requested treating all claimed results as correct. Only the rectangular multiplication theorem is needed as a nonclassical premise for the algorithms. The analytic inequality and recurrence optimization are mathematical statements about an explicit real function and are proved without assuming the correctness of an upstream complexity claim.

## ProveIt sources inspected

Repository: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems

The GitHub connector was used to list `docs/theorems`, read `README.md`, inspect the recursive tree of `docs/theorems/web` (tree SHA `d58cd15196bd4191ad36061ad88510c581b7a6aa`), and inspect relevant local package descriptions.

### Input R (primary premise)

- [Family 107 Lean scope note](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/lean.md), blob `220829f364c2ef0ddac333f1f611fa5f50fc1535`. Explicit formula, formal division-free model over every field.
- [Family 379 Lean scope note](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md), blob `c2802f8ff071abfd34153f02e615880af1e6e360`. Links to comparator, declared proof location and challenge configuration.
- [Original comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean#L121-L131), blob `3dad39587df3a08b3904bf258eae27b863553e4b`. The retrieved source defines formal correctness and admissible exponent, then states `rectangular_exponent`. The comparator uses `sorry` as a statement scaffold, which is not proof certification. No independent Lean validation of the separate solution file was performed.

For sorted nonnegative dimension exponents x >= y >= z, the stated exact formal exponent is

    W(x,y,z) = x+y+max(0,(x+y)z-xy)^2/(4xyz),

with zero correction on coordinate planes. The paper proves the square-root sublevel identity directly from this function.

The catalogued manuscript [379.6, exact square exponent](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md), blob `03bd503e376165221cec01f6d41f6672a0232268`, was also inspected. The full rectangular identity, not merely the square value, is critical to the new lower bound.

### Other relevant material inspected

Local package README files were read for `asymptotic_sum_formula` (curved simplex and exact sum law; also dense clique substitutions), `heterogeneous_matrix_batches`, `four_cycle_research` (noninduced four-cycle counting and sensitivities), `sparse_chain_complexity`, `scalar_matrix_complexity_2026-12-01`, `proveit_complexity_dec02` (block tensor networks and fine-grained exponents), `weighted_threshold_research`, and others. The local TCS index listed 80 packages. Several other catalogued web topics (including Anthropic bounded-width CNF counting and arithmetic lower bounds) were examined for possible research directions but are not mathematical dependencies of this paper. This was a targeted examination, not exhaustive review of every result in the catalog; some attempted package README paths returned 404. No finding of priority follows from absence in the inspected titles/descriptions.

## External prior art

Dalirrooyfard, Mathialagan, Vassilevska Williams, Xu, [Towards Optimal Output-Sensitive Clique Listing or: Listing Cliques from Smaller Cliques](https://arxiv.org/abs/2307.15871), v2 (March 21, 2024), STOC 2024, pp. 923-934, DOI [10.1145/3618260.3649663](https://doi.org/10.1145/3618260.3649663). The PDF was inspected, in particular its printed pages 14-21: Lemma 2.6, Algorithm 1, Examples 3.3-3.4, and Propositions 3.7-3.8. The authors give the three-way recursion and the known fixed-gap upper bound O(k^{-log_(3/2)(omega/(omega-1))}) on its excess exponent, and a lower bound of order k^{-log_(3/2)2}. The main contribution here is the new matching lower bound for the explicit rectangular law and its uniform-in-h, exact-lattice refinements. The prior-art paper also contains the edge-indexed sparse K4/K5 contraction and previous numerical exponents; the paper here does not present this algorithm as a new invention. A targeted web search did not establish worldwide priority for the sharper recurrence law.

Baur and Strassen, [The complexity of partial derivatives](https://doi.org/10.1016/0304-3975(83)90110-X), Theor. Comput. Sci. 22 (1983), 317-330. Reverse-mode differentiation is classical, and the paper gives the direct constant-cost gate argument for the needed extension.

## Scope

The exact exponent premise is accepted as requested, not independently established. The lower bound optimizes the particular cost recurrence, not graph-dependent matrix-product complexity, nor arbitrary algorithms. The upper bound uses rational fixed-base bilinear schemes and modular arithmetic; finite tests use only naive contraction. No formal proof assistant or independent referee reviewed the new result. No GitHub writes were made.
