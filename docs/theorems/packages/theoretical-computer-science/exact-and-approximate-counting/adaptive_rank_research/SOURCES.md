# Source and dependency audit

The GitHub connector was used to read the ProveIt `main` theorem directory, its main README, the `web` README, the OpenAI and Anthropic theoretical-computer-science indexes, and selected packages. This was a targeted survey, not a read of every theorem or every proof in the repository. The following are the actual inspected source identifiers.

| File or source | Git blob SHA | Role |
|---|---|---|
| [ProveIt main theorem README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md) | `ebc6898025d9c5460a606c5aac0a3a775f322c18` | Package index |
| [Web theorem README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md) | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Vendor and Hexagon scope, pinned vendor snapshots |
| [Hexagon complexity catalog LaTeX](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/hexagon_complexity_catalog.tex) | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` | Section inventory, not a proof dependency |
| [Rank-interaction paper](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/rank_interaction_counting/main.tex) | `3423122e62bd1606bdf20d3245bcff151a7347c2` | Baseline theorem, core and integral rank factorization, balancing argument, original-marginal caveat |
| [Rank-interaction source notes](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/rank_interaction_counting/sources.md) | `51374bc9c1b1c71fdbbcf89c9f3c54944a2a7b6d` | Prior dependency provenance |
| [A3 README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/README.md) | `c0895e0c41b20722a2d3e8065fd264b5b261dded` | Anthropic source pointers |
| [A3 statements](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md) | `5c346ed84c9aad974741786ddb47d6bb79bf68f1` | AF-E01/02 are main #CNF results; not themselves the weighted clique interface |
| [Anthropic PaperIndex.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/eth/proof/PaperIndex.lean) | `feb17e702ea525781ea3bb4755c3a9d5223e79b5` | Checked comments on clique theorem, counted-state model, level growth and selection |
| [Precision-extension paper](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/interaction_cycle_rank_simulation/paper.tex) | `1147b6e1ab12dfdf8577b2633c5ffa267c064825` | Lemma “Precision and coefficient-module extension”; source entry-query interface; digit-polynomial and CRT proof |
| [Block Holant paper](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/block_holant_research/paper.tex) | `03486340bb12abed0c5b4c3513a66fd3161f00e5` | Closest inspected polynomial-space fixed-alphabet result |

The exact accepted clique interface is Lemma 2.1 of the new paper, as stated in the baseline rank-interaction paper. The checked `PaperIndex.lean` aliases include `PaperIndex.cliquesOfAllLevelsInCountedOperations`, `PaperIndex.theRecursionMeetsTheHypothesis`, `PaperIndex.oneLog.PairsToBound.thetaOfThePairs`, and `PaperIndex.oneLogFromLevels.QueryMachines.Bridge.pickOfFacts`. The underlying Lean proof was not built; the new note assumes the result rather than inferring it from #SAT alone.

The accepted precision interface is Lemma 2.2 in the new note, taken from the precision-extension paper, which itself modifies the recursion of OpenAI's [pinned quantitative appendix](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex). The new proof only uses root precision `O(u log u)`, truncation degree `O(u^2)`, and polynomial-time, polynomial-space callbacks. It does not claim a broader degree condition for that recursion. The explicit-table corollary in the earlier precision paper is not silently applied to exponentially long tables; the proof reconstructs the digit-polynomial argument using callbacks.

## Related literature and novelty limitations

- J. Wang, [Exponential time complexity for contracting tensor networks](https://doi.org/10.1093/comjnl/bxaf082), The Computer Journal 69 (2026), 613–626. A targeted web search returned CP-decomposition and separator algorithms for planar and minor-free networks. This is related to rank-label/spin decompositions, but differs from the unrestricted-topology conditional profile here.
- [Complexity of Inference in Bayesian Networks](https://lips.cs.princeton.edu/complexity-of-inference-in-bayes-nets/), Princeton LIPS overview. Circuit/SAT-based hardness of Bayesian inference is classical. The new observation is the explicit reduction respecting the particular rank-cancellation core, positivity, rank-two, and degree-three restrictions, not the general fact of inference hardness.
- Kannan–Bachem [integer normal forms](https://doi.org/10.1137/0208040), classical polynomial-bit rank factorization dependency inherited from the baseline paper.

No independent priority certification, formal verification, or exhaustive literature/repository audit is asserted. No AxiomMath result is required by the proofs.
