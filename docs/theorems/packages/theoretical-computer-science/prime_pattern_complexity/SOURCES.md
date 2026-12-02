# Source audit

Inspected 2 December 2026 via GitHub and public source retrieval.

## Repository survey

- [ProveIt theorem index](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems), including its package README and sampled theorem list. README blob `123c68ad4a35b49324b9fd1e2d44631d88462370`.
- [Web theorem index](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web), including the Anthropic/OpenAI category indices and Hexagon catalog. README blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`.
- [Hexagon complexity catalog, C01/C16/C17](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/hexagon_complexity_catalog.tex), blob `ae5b0eff3dfa8c66ec0da52249b22a640444242e`.
- [Anthropic AF-E01/02](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md), with pinned [upstream theorem](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/eth/MainResults.lean). The quantitative counting background is used via Ni, not a new reduction from #SAT alone.

## Direct mathematical dependencies

1. Jiayan Ni, [Exact Prime Counting and Deterministic Prime Finding in Time N^{o(1)}](https://hexagonmath.org/2612.00123v1), version 1, 1 December 2026. [PDF](https://hexagonmath.org/pdf/2612.00123v1). Proposition 2.5 and Theorem 2.6: arithmetic count compiler (constant-size, O(B)-bit, level-zero specialization). Lemma 3.1: prime-indicator identity. Definition 10.3, Theorem 10.4 and Corollary 10.5: admissible analytic counting and permitted functions. The manuscript source was read and relevant pages inspected. This is the necessary algorithmic input for all the fast exact claims. Its arithmetic and analytic counting hypotheses are stronger than merely assuming a subexponential fixed-width #SAT solver.
2. OpenAI, [Joint Dickman law for consecutive integers](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/number-theory/012-independent-largest-prime-factors/012.1-the-joint-dickman-law-for-consecutive.md), catalog blob `20420e8cb23f40c59373645ed976c97fa53ca238`. [Pinned upstream statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/build/sections/introduction.tex#L19-L29). Used only for the convergence of the exceptional count and fixed-tolerance certified approximation, not for exact truncation counts.
3. OpenAI, [Poisson–Dirichlet law for prime predecessors](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/number-theory/011-prime-factor-statistics/011.2-the-poisson-dirichlet-law-for-prime.md), catalog blob `a191adb12055a3ec23ea6c29ee5825b6b33fab37`. [Pinned upstream statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026/build/sections/01-introduction.tex#L30-L41). Used for the interpretation of the exact finite CDF, not for its computation.

## Novelty and evidence

Ni already supplies the general admissible-sum engine. The correlated factor expansions and finite bounded-event histogram inversion are reductions to that engine, not a new underlying counting algorithm. The paper makes explicit what is inherited and what is derived. A targeted search of ProveIt for Goldbach representations, twin-prime counting, and Ramanujan sum prime counting, and a public search for the prime-counting paper and correlated extensions, did not establish an earlier matching presentation of the histogram construction. Neither the targeted search nor the directory survey is an exhaustive priority review. The assumption of correctness extends to the imported results, not to any claim of independent verification. No new Lean formalization or replay of upstream proof artifacts was done.
