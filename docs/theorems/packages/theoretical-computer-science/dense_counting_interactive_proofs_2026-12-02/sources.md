# Source and dependency ledger

Repository: `VladimirReshetnikov/ProveIt`. The top-level and `web` catalogs were inspected through the GitHub connector. The following relevant files were checked at commit `7551e543e5480a87a1fb7071fabc02924769241f`.

| Source | Git blob SHA | Role |
|---|---|---|
| [Main README](https://github.com/VladimirReshetnikov/ProveIt/blob/7551e543e5480a87a1fb7071fabc02924769241f/docs/theorems/README.md) | `c4826c82d0f16da3dd07dddd5b340ef095320d56` | Catalog screening |
| [Web README](https://github.com/VladimirReshetnikov/ProveIt/blob/7551e543e5480a87a1fb7071fabc02924769241f/docs/theorems/web/README.md) | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Vendor catalog and coverage |
| [AF-E01 statements](https://github.com/VladimirReshetnikov/ProveIt/blob/7551e543e5480a87a1fb7071fabc02924769241f/docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md) | `5c346ed84c9aad974741786ddb47d6bb79bf68f1` | Sole nonclassical imported theorem |
| [Weighted counting manuscript](https://github.com/VladimirReshetnikov/ProveIt/blob/7551e543e5480a87a1fb7071fabc02924769241f/docs/theorems/packages/theoretical-computer-science/weighted_counting_transfer/paper.tex) | `037f8dbdeb61c8d928b55cd57bac890e7b5eb478` | Digit-index histogram method and dense hard constraints; the needed growing-alphabet version is proved here |
| [Dense CNF gate manuscript](https://github.com/VladimirReshetnikov/ProveIt/blob/7551e543e5480a87a1fb7071fabc02924769241f/docs/theorems/packages/theoretical-computer-science/dense_cnf_gate_complexity/paper.tex) | `e2b0066b9ac28fc044a191a91d5e5dd3765dbd39` | Signed compilation motivation; the specific gate identity is proved here |

Upstream formal statement link: [Anthropic MainResults.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/eth/MainResults.lean), as identified by the web catalog. Its Lean proof was not independently executed in this task.

## Related work

- Vaani Goenka and Mahabir Prasad Jhanwar, *Subexponential-Time Provers for Sparse #3SAT*, [arXiv:2611.41330v1](https://arxiv.org/html/2611.41330v1), 30 November 2026. The HTML manuscript was inspected, particularly its stated scope and weighted-counting reduction (Sections 1, 3, 5). It establishes a sparse subexponential prover bound, using one weighted factor per clause in the general reduction. The present packet targets density-sensitive residual-scope compression; it does not claim a better sparse exponent.
- Carsten Lund, Lance Fortnow, Howard Karloff and Noam Nisan, *Algebraic methods for interactive proof systems*, JACM 39 (1992), 859–868. Classical sum-check framework.

The search was targeted rather than an exhaustive novelty/priority audit. All new claims are mathematical implications of the accepted AF-E01 premise and classical facts, with explicit proofs in the manuscript. No repository changes were made.
