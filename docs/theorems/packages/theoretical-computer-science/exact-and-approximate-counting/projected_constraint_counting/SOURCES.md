# Source provenance and assumptions

The ProveIt GitHub connector was used on branch `main` on 2026-12-02. Both requested directories were listed, and the local README (including the 84-package theoretical-computer-science index), web README, web theoretical-computer-science family index, AF-E01, family 378, and the closely related connectivity papers were inspected. Additional family synopses (matrix multiplication, matching, factorization, logspace, etc.) and selected counting packages were screened when choosing the research direction. The search was targeted, not a complete reading or proof audit of every catalog entry.

| Path relative to `https://github.com/VladimirReshetnikov/ProveIt/blob/main/` | Blob SHA returned by the connector |
|---|---|
| `docs/theorems/README.md` | `39ef9fa9859ab261324e7c3de8eca6508674b547` |
| `docs/theorems/web/README.md` | `985b403abcdc6749a166aefe6a974b19fb85d911` |
| `docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md` | `5c346ed84c9aad974741786ddb47d6bb79bf68f1` |
| `docs/theorems/web/openai/theoretical-computer-science/378-disproof-of-the-exponential-time/README.md` | `d49d5aa0350beb09e8f6d117b7de0e88feb52adb` |
| `docs/theorems/packages/theoretical-computer-science/connectivity_complexity_breakthrough/paper.tex` | `3ab064c709137cff491b6b4e2883cc6846043d1c` |
| `docs/theorems/packages/theoretical-computer-science/complexity_transfers_2026-12-02/linear_hash_connectivity.tex` | `ef7b2e8d7ebfc5eb2a457c4e18b7b373e4f89b43` |

## Mathematical inputs

1. **AF-E01**, one uniform deterministic exact k-CNF counting machine. See [ProveIt statement](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md) and the catalog's [pinned upstream Lean statement](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/eth/MainResults.lean). Used as a premise. No independent proof or Lean run was performed. The paper uses both the dense/variable-count bound and, in the sparse refinement, the clause-count bound. Polynomial-space complexity is not assumed.
2. **Linear-size pairwise-independent hashing**, as stated in the local connectivity papers. Classical source: Yuval Ishai, Eyal Kushilevitz, Rafail Ostrovsky, Amit Sahai, *Cryptography with constant computational overhead*, STOC 2008, 433–442. [DOI](https://doi.org/10.1145/1374376.1374438). Additional corroborating web result: [Fast Bounded-Independence Functions and Their Duals, ITC 2026](https://drops.dagstuhl.de/storage/00lipics/lipics-vol385-itc2026/html/LIPIcs.ITC.2026.8/LIPIcs.ITC.2026.8.html). This is used only for the randomized approximation and almost-uniform generation bounds.
3. **Predecessor techniques.** [Counting with Connectivity Gates at the New #SAT Scale](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/connectivity_complexity_breakthrough/paper.tex) has parity gates, signed complements, canonical local minima in path-free classes, component-count interpolation, and relative counting via linear-size hashing. [Removing the Exponent Loss in Connected-Subset Counting](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/complexity_transfers_2026-12-02/linear_hash_connectivity.tex) also uses linear-size hashing for connected subsets. These mechanisms are credited and not claimed as new in isolation. The extensions in this note are proved from scratch using these ideas.
4. OpenAI [family 378](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web/openai/theoretical-computer-science/378-disproof-of-the-exponential-time), snapshot `3344da59991ed94f9ba711217b29c1d760badfa6`, was also inspected. It is related but is not an additional hypothesis of the new proofs.

## Novel deductions and scope

- Arbitrary common-prime modular truth gates with prime-power lifting via an integer polynomial of degree `O(qs)` and no circuit depth blowup.
- A projected (not witness) relative count for dense list-permutation gates and affine-system residue gates.
- A two-degree ordered-tuple component polynomial with rational extrapolation, valid even when the consistency constraints have cycle monodromy; its use in arbitrary Boolean combinations of graph predicates.
- Canonical-root signed tuple cancellation for exact counting on fixed induced-path-free graph classes.
- A uniform growing-alphabet analysis, a sparse-density refinement, and a bounded-affine-fiber exact projector.

These claims delimit the proposed contribution relative to the inspected catalog. A targeted web search for projected counting, modular counting, and the hashing theorem was not an exhaustive prior-art search. No global priority claim is made. All finite checks are independent of the imported algorithms and cannot establish their correctness or their runtime.
