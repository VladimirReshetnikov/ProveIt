# Source and novelty audit

## Repository inspection

Both directories were inspected through the GitHub connector:

- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web

The root README identified 364 research packages; the web README reported the December 1 vendor-catalog snapshot and December 2 Hexagon catalog snapshots. The root README, excerpts of RESULTS.md, the theoretical-CS and combinatorics index, the OpenAI category index, the Anthropic index, and the Hexagon complexity catalog (especially C02) were read. Selected papers in the root package collection were read in relevant detail, including the weak-spin hierarchy, local inference near uniform assignments, and near-identity permanent papers. The inspection was targeted, not a complete audit of all packages or proofs.

## Imported lower bound

- ProveIt web entry AF-V02, [arithmetic circuit lower bounds statements](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/arithmetic-circuit-lower-bounds/statements.md), Git blob `9fe17b4108f523032e234f928483f233a8d5b1f3`.
- Actual upstream Lean statement, [Statement.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/vp-vnp/Statement.lean), pinned commit `487d55985d80f85f6b749248c513ec43eae38336`: `Approximates` and `MainTheoremApprox`. The statement counts constants and variable nodes; it requires the polynomial over Laurent series to have no negative-order coefficients and constant term equal to the target. The paper accounts for the constant-factor difference in circuit size and uses rational-function approximants, which embed into Laurent series.
- [Solution.mainTheoremApprox](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/vp-vnp/Solution.lean#L39) is named in the catalog's Lean notes; its proof was not replayed.
- [Hexagon record 2611.00954v1](https://hexagonmath.org/2611.00954v1), as identified by the ProveIt Hexagon complexity catalog, entry C02.

## Repository proof ingredients

- [One weakly interacting spin model realizes the entire strict Valiant hierarchy](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/spin_hierarchy_research_2026-12-02/paper.tex), Git blob `8ee3adb86f1949552033c6aff93046a3cb8acd16`. The hard-core equality wire, two-edge soft-model realization, and marginal recursion were adapted and are proved explicitly in the new manuscript. No use is made of that paper's separate claimed hierarchy lower bounds.
- Nearby work: [Exact local inference near the uniform assignment model](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/local_inference_hardness_2026-11-30/paper.tex), blob `c4e05ae810eaab8d3b15b87e421e3ebdde9d9d4e`, and [Permanent hardness arbitrarily close to the identity](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/near_identity_permanent/paper.tex), blob `3060b8bf6a9dcbc526222d289a3fbb2f709b47e1`. Those papers concern exact evaluation, rather than the new strict marginal-threshold and runtime-tail theorem.

## Classical literature and searches

- P. Bürgisser, [The Complexity of Factors of Multivariate Polynomials](https://arxiv.org/abs/1812.06828), corrected version of FoCM 4 (2004), 369–396. Definition 2.1 and Remark 1.4(2) give the approximative complexity model and polynomial overhead for an irreducible factor of a nonzero multiple, independent of the degree and multiplicity of that multiple. Section 4 already treats randomized graph-decision complexity; the general decision-to-computation idea is not claimed new.
- L. G. Valiant, [The complexity of computing the permanent](https://doi.org/10.1016/0304-3975(79)90044-6), TCS 8 (1979), 189–201.
- The public literature search used combinations of “randomized algebraic decision tree complexity exact Ising marginal threshold partition polynomial”, “algebraic decision complexity spin system marginal threshold probability half”, “Bürgisser factor complexity”, and “irreducibility multivariate Ising partition function connected graph”. It surfaced Bürgisser's classical transfer, general randomized/topological computation-tree lower bounds, and high-temperature approximation results. A recent [deterministic permanent graph-decision lower-bound discussion](https://github.com/1337isnot1337/solved-conjectures/issues/247) is also closely related. No exact match to the all-site strict-threshold, local expected-time and near-independence combination was located in this targeted search. The search is not exhaustive; historical priority is not certified.

## Dependency summary

AF-V02 is the sole recent imported lower-bound assertion. The connected graph construction, irreducibility lemma, positive boundary factor and local measure/runtime-tail argument are derived in the paper. The rational-input counting reduction uses the classical permanent #P-completeness result and exact polynomial interpolation; the approximation theorem uses the proved recursion and elementary contraction estimate. Neither depends on AF-V02. No independent proof replay of AF-V02 or Lean formalization of the new work was performed.
