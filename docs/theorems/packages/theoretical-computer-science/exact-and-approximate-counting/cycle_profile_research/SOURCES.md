# Sources and scope

The GitHub repository was inspected via the GitHub connector, including the main theorem catalog, its web subdirectory, and relevant source packages. The active branch moved during the research; the following pinned snapshot contains the relevant files.

Repository: https://github.com/VladimirReshetnikov/ProveIt
Commit: `67762a0a597be3adf751aec9b16e020d8ee3249a`

| Path relative to repository root | Git blob SHA |
|---|---|
| `docs/theorems/README.md` | `0ef41b14351c2ae0b3bdfb96d35c5c0043926dd2` |
| `docs/theorems/web/README.md` | `985b403abcdc6749a166aefe6a974b19fb85d911` |
| `docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md` | `5c346ed84c9aad974741786ddb47d6bb79bf68f1` |
| `docs/theorems/packages/theoretical-computer-science/hamiltonian_feedback_rank_2026-12-01/main.tex` | `bada39eb9b7c73f708e80357a0de4a6badd57773` |
| `docs/theorems/packages/theoretical-computer-science/sparse_lowrank_exact_research/README.md` | `48f9b572f5bc7296bf5ff58c1852ac1ab9e08991` |
| `docs/theorems/packages/theoretical-computer-science/rank_interaction_counting/main.tex` | `3423122e62bd1606bdf20d3245bcff151a7347c2` |

The main catalog and package index were screened for overlapping work; the web catalog's Anthropic counting and thin-matrix statements and OpenAI theoretical computer science inventory were considered. The actual imported premise is the uniform clique-contraction interface as stated in the Hamiltonian and rank-interaction papers. Their source is Anthropic's ETH development, pinned at `487d55985d80f85f6b749248c513ec43eae38336`: https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/eth/proof/PaperIndex.lean . This proof index was inspected, but the upstream Lean development was not rebuilt. The premise is taken as correct as stipulated in the request. The top-level AF-E01 statement alone is not used as a substitute for the stronger clique interface.

A targeted literature screen included Barvinok's fixed-rank permanent result (https://doi.org/10.1287/moor.21.1.65) and Sra's work on cycle-weighted permanents and MacMahon generating functions (https://suvrit.github.io/papers/macperm1/). These are acknowledged as related classical/recent results, not as proofs of the new complexity bounds. The novelty screen is not exhaustive. The proof uses classical cycle spaces, graph block decomposition, interpolation, and the formal log-determinant identity. No claim of originality for those individual tools is made.
