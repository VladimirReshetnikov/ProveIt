# Source provenance and related work

Retrieved December 1, 2026 using the GitHub connector for the requested repositories. All external claims are accepted as premises where used, as requested by the user. The sole nonclassical algorithmic input to the proof is the clique theorem below.

| Source | Relevant material |
|---|---|
| [Anthropic formal-math](https://github.com/anthropics/formal-math/tree/main/eth) | Theorems A(b), B, D(b); [PaperIndex.lean](https://github.com/anthropics/formal-math/blob/main/eth/proof/PaperIndex.lean), blob `feb17e702ea525781ea3bb4755c3a9d5223e79b5`. Aliases `cliquesOfAllLevelsInCountedOperations`, `theRecursionMeetsTheHypothesis`, `oneLog.PairsToBound.thetaOfThePairs`, `oneLogFromLevels.QueryMachines.Bridge.pickOfFacts`. These specify the integer table-query contraction and its bounds; see Section 2. |
| [ProveIt incoming sparse-plus-low-rank permanent/hafnian note](https://github.com/VladimirReshetnikov/ProveIt/blob/f566fb0f3fb7e8f0e80596261050d1291b9aecb5/docs/incoming/sparse_lowrank_exact_research/main.tex) | Preceding sparse/low-rank counting result. Inspires the structural parameters and arithmetic transfer; does not enforce one-cycle connectivity. |
| [OpenAI math catalogue](https://github.com/openai/math/blob/main/CONTENTS.md) | Blob `7d4a8770643439016a70f23a4524d0ebacc78900`. Families 107, 113 and 378; related algorithmic claims, not additional premises. |
| [AxiomMath ERH](https://github.com/AxiomMath/erh-totally-real) | README blob `45d32957cf2ea12564176713cbfa745dd514d4a5`; not used. |
| [Vaibhav Tulsyan, Counting Hamiltonian cycles in sparse graphs in subexponential time, assuming the new #SAT algorithms](https://hexagonmath.org/2610.00672v1) | October 31, 2026. Prior work: sparse Hamiltonian counting; the present note does not claim this result as new. |
| [Baitian Li, Counting Perfect Matchings and Hamiltonian Cycles Faster](https://doi.org/10.4230/LIPIcs.ICALP.2026.138) | ICALP 2026. General integer-weighted Hamiltonian-cycle algorithm for comparison. |

Novelty search: inspected root catalogues, searched ProveIt for `Hamiltonian sparse low-rank`, `Hamiltonian cycle low-rank`, and `sparse-plus-low-rank`, and searched public literature for subexponential sparse Hamiltonian counting and low-rank Hamiltonian-cycle sums. No matching combined bound was found in the retrieved sources. This does not exhaust the literature or unpublished/binary incoming archives; global priority remains unverified. The upstream Lean proof was not replayed. The new note includes a human-readable proof and finite exact checks, not a Lean formalization.
