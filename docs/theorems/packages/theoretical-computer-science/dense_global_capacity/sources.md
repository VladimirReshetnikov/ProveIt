# Source provenance and proof audit

Read through the GitHub connector on December 2, 2026. The user-requested root and web subdirectory were both inspected. This was a targeted survey, not an exhaustive review of every theorem or source proof.

## Exact dependency

- ProveIt local predecessor: [capacity-mass paper](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/mass_budget_counting/paper.tex), blob `42e6da71eee689e8d9612f2996c75e9d9d6c9aa3`. Main theorem and the compressed incidence/mass construction, finite-difference fallback. The current paper explicitly reconstructs the core and extends it; it does not require the local result as an extra black box.
- [OpenAI source, Boolean tensor contraction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex), pinned commit `3344da59991ed94f9ba711217b29c1d760badfa6`, blob `80389ac39d987133b71b2ddc2593e6fcdd99871a`, label `thm:tensor-contraction`. Sole nonclassical black box; accepted under the user's premise.
- [Catalogued family 378.1](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/378-disproof-of-the-exponential-time/378.1-the-exponential-time-hypothesis-is-false.md), blob `734300dc2f30bd148ece70919487e8c6d89cd921`.

## Other inspected sources

- [Root index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `ebc6898025d9c5460a606c5aac0a3a775f322c18`.
- [Web index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`.
- [OpenAI TCS index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/README.md), blob `40b5c60b1e36e1288be84d5cc0bc0a0b2b353067`.
- [Anthropic AF-E01 and AF-E02](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md), blob `5c346ed84c9aad974741786ddb47d6bb79bf68f1`. Not used as a premise.
- Related local package READMEs: [weighted counting](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/weighted_counting_transfer), [projected constraints](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/projected_constraint_counting), [block Holant](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/block_holant_research), [rank interaction](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/rank_interaction_counting). Other candidate READMEs were screened before choosing the capacity-mass problem.
- Limited public literature search: [Bannach and Hecher, KR 2025](https://proceedings.kr.org/2025/8/kr2025-0008-bannach-et-al.pdf), [Subexponential Weighted Counting and Exact Optimisation, index excerpt including Proposition 6.23](https://hub.valency.io/works/W_k8mwz4m8). These are related work, not imported hypotheses; the search was not a full priority audit.

## Proof obligations

| Obligation | Mechanism |
|---|---|
| Bijection of core assignments and expanded tensor terms | Unique heavy branch, block metadata, composition ranks and retained local vectors |
| Wire and entry bound | B = Theta(K^0.9/log K), total core wires O(H), degree below K^0.9, local enumeration 2^O(K^0.9) |
| Outer branch cost | M <= K^1.5; metadata logarithm O(K^0.7 log^3 K) = o(K/sqrt(log K)) |
| Arbitrarily large binary K | If K > M^2, enumerate interval candidates in polynomial input space |
| Finite-difference filter | Total-degree isolation, factorial multiplier, odd-part inversion after removing 2-adic valuation |
| Precision | Core solution count <= binom(M+K,K); add at most J bits for factorial division |
| Summary tree | Unique valid code per monoid element, unique internal multiplication outputs; edge subdivision for bipartiteness |
| Character filter | Block-level residues keep polynomial degrees bounded; exact cyclotomic remainder and integer division, including even q |
| Signed side constraints | Sum x_j <= K from nonnegative core; unique signed decoding modulo 2 K W_i + 1 |
| Comparison | Strict improvement in the stated prior upper bound, not a lower bound on competing algorithms |

The proofs are written, not machine-formalized. The reported finite checks do not independently establish the source theorem or the universal asymptotic bounds.
