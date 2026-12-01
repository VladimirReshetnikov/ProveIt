# Source and dependency audit

Inspected on 2026-12-01 via GitHub connector (the hashes below are blob hashes, unless specifically marked commit).

| Source | Role |
| --- | --- |
| [Anthropic formal-math, eth/MainResults.lean](https://github.com/anthropics/formal-math/blob/main/eth/MainResults.lean), blob `1c62a550fa1e4cbec65bb7112f92ad67589afddc` | Imported uniform deterministic exact bounded-width counting time, `MainResults.MainTheorem`. For fixed width, use variable-number term, not clause-number term. The theorem's encoding and nondegeneracy promises are addressed in the paper. |
| [OpenAI math, The Exponential-Time Hypothesis is False](https://github.com/openai/math/tree/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026), `build/main_full_version.tex` blob `f7af85e623b58e0ca9f4b9416916d442defa963a` | Manuscript's sharper time and polynomial-space claim, theorem label `thm:main`. |
| [OpenAI Lean scope family 378](https://github.com/openai/math/blob/main/lean/docs/378.md), blob `223bbe187394bffca8a2c7ba1656538bfba26e3b` | Documents weaker extra-loglog time exponent with polynomial space; not conflated with the sharper manuscript rate. |
| [ProveIt signed multicover research](https://github.com/VladimirReshetnikov/ProveIt/blob/83204ea8d6c97859f51253b5ee5174fd51cf9942/docs/incoming/signed_multicover_research/paper.tex), commit `83204ea8d6c97859f51253b5ee5174fd51cf9942`, blob `28fa7eac036158646674a2b9b1743a9b84950c82` | Motivates per-assertion projection, tight-neighborhood variables for inclusion-minimal domination, and the explicit research question on connectivity. Modular extension and approximate counting proved here. |
| [AxiomMath ERH totally real](https://github.com/AxiomMath/erh-totally-real), README blob `45d32957cf2ea12564176713cbfa745dd514d4a5` | Inspected; not a mathematical dependency of this result. |

## Related work (not imported premises)

- [Cygan et al., Solving Connectivity Problems Parameterized by Treewidth in Single Exponential Time](https://arxiv.org/abs/1103.0534), Cut & Count. Consistent-cut parity cancellation is established prior art; the paper uses a general prime-modulus coloring identity.
- [On the Sparsity of XORs in Approximate Model Counting](https://pmc.ncbi.nlm.nih.gov/articles/PMC7326560/). Sparse parity hashing and bucket-based approximation are established prior art. The new quantitative use here permits subexponentially many small-variable tests.
- [Tulsyan, Counting Hamiltonian cycles in sparse graphs in subexponential time, assuming the new #SAT algorithms](https://hexagonmath.org/2610.00672v1), October 2026.
- [Wu and Wang, Counting Feedback Vertex Sets of All Sizes in Subexponential Time, Conditionally](https://arxiv.org/abs/2611.02548), November 2026. Related exact sparse counting; not a proof of the approximation theorem here.

Focused literature and repository search only. No exhaustive novelty verification or formal verification of the new transfer is claimed. The exact mathematical proofs in the report use standard Bertrand, Hoeffding, and elementary Hamming-ball bounds in addition to the stipulated #CNF theorem. They do not require ERH or any unverified new hypothesis beyond that imported theorem (and the manuscript space guarantee if space is claimed).
