# Source inventory and dependency ledger

Retrieved using the GitHub connector on 2026-12-02. Repository reads only; no writes. The ProveIt paths below were inspected on `main`, with observed blob IDs recorded (the branch itself is moving). The OpenAI source was inspected at its catalog-pinned commit. All mathematical claims from the named catalog inputs are taken as correct, as requested; this is not an independent verification of the full input proofs.

## Catalog review

- [ProveIt theorem directory](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems): `README.md` blob `8296a0f8ab14969a6409a2b3a0bf412afa739b73`, lists 289 local packages at retrieval. Relevant local packages include mixed Ramsey, Ramsey multiplicity, triforce multiplicity, sparse canonical Ramsey, and many Euclidean Ramsey packages. The `highlights.tex` index (blob `df99e0cd7062de5c9cf5b19486d402d9ecc33d3e`) was also inspected.
- [Web catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web): `README.md` blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`. Its OpenAI combinatorics directory contains families 155–192 (with gaps). The family directories for off-diagonal Ramsey, hypercube Ramsey, Euclidean Ramsey, cycle–clique Ramsey, quasipolynomial Szemerédi and Sidorenko counterexamples were located. The main statements of 170.1, 170.2, 171.1, 172.1 and 189.1 were read. The separate `hexagon_catalog.tex` was keyword-screened (blob `84d8803d9dfe222bf84535cf7d153ce71ee63067`). The overall source review is targeted, not a reading of every theorem in the 1.55 MB local RESULTS.md or every web manuscript.
- The local `ramsey-multiplicity`, `triforce_ramsey_research` and `sparse_canonical_ramsey` papers were inspected for alternative approaches. They are not dependencies of the new result.

## Direct inputs

1. [Local mixed Ramsey paper](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/combinatorics/mixed_ramsey_research/paper.tex), blob `5de3121e9712660f4c15b099c1a66d0667811aff`.
   - `lem:flag-whp` (lines 82–101): high-probability sharp seed in dimension d>=5.
   - `lem:flag-count` (lines 103–135): marking scan and crude tuple count. We independently present the scan and derive the new ambient schedule property, which is not the old counting assertion.
   - `lem:tal`, `thm:transfer` (approximately lines 215–277): certificate concentration and the abstract triangle-layer transfer; the latter is imported only for the h>0 part of the new theorem.
   - Final research directions (near lines 317–321) explicitly identify transfer to larger forbidden cliques as an open direction in that note.
2. [Family 170.1 catalog statement](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/combinatorics/170-sharp-logarithmic-exponents-for-off/170.1-the-sharp-logarithmic-exponent-of-r-5-t.md), with original [pinned source directory](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Sharp-Logarithmic-Exponent-of-r-5-t-September-24-2026/build).
   - `flags-entropy.tex`, blob `214176e99eb9dd4f01dcd5751935e12decd0e817`, especially lines 187–225: bounded stream-marginal density, selected entropy, and conditioning.
   - `compression-tree.tex`, blob `29cf87f9639e2e2564952adb0f440d0f9926cc00`, lines 295–394: `prop:compression-stage`, `thm:stream`, `eq:D-recurrence` and final marking. This is used to derive the d=4 high-probability seed by conditioning on a positive-probability failure event and applying the same uniform finite iteration. The source explicitly allows bounded marginal density.
   - `final-conversion.tex`, blob `848451df4a81bdb5fd71beaa8a0b537ab1839e18`: prime-to-integer conversion.
3. [Family 170.2 catalog statement](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/combinatorics/170-sharp-logarithmic-exponents-for-off/170.2-sharp-logarithmic-exponents-for-fixed.md), blob `46ec04d75762558ca72292fbae669f9ebefa358c`; original [pinned source](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections).
   - `01-foundations.tex`, blob `a4caf964bda73501cf9af7279ce395d20fd15f03`: simultaneous rectangle occupancy and selected-tuple entropy.
   - `04-marking.tex`, blob `e98c9d551057d87845f638b3a790b1488bfd3718`: marking and collision bounds.
   - `05-compression.tex`, blob `6d6ec28465ec50f8f4aed8eccb742ca7f335f620`: `comp:step`, uniform compression with a fixed domination constant.
   - `06-conclusion.tex`, blob `2ab882b46ef2527b1c0311b33059d84d61f29e63`: `end:one-step-budget`, `end:final-budgets` and bounded iteration. The local high-probability lemma derives from these. No attempt is made to invoke the rectangle occupancy lemma at the larger multicolor ambient order.
4. [He–Wigderson (2020), Multicolor Ramsey Numbers via Pseudorandom Graphs](https://doi.org/10.37236/9071): general upper bound, and comparison with their conditional lower bound. The upper bound is unconditional; the lower bound in their abstract depends on weakly optimal pseudorandom graphs.
5. Talagrand (1995), Concentration of measure and isoperimetric inequalities in product spaces, Publ. Math. IHÉS 81, 73–205: convex-distance inequality. The independence-number tail is derived in the new manuscript.
6. [Andrades–Campos–Morris (2026), On the multicolour Ramsey numbers R(3,3,k)](https://arxiv.org/abs/2609.28455): indirect dependency through the local triangle transfer. Not independently re-proved here.

## Novelty comparison

- [Bradač, Off-diagonal Ramsey numbers, v3](https://arxiv.org/html/2605.28793v3), 16 June 2026: ordered projective construction; sharp polynomial exponents for fixed off-diagonal Ramsey numbers; discusses random homomorphism overlays and diagonal multicolor numbers. The scan-based direct overlay benchmark in this note is supplied with its own proof.
- Targeted web searches for fixed-clique multicolor off-diagonal Ramsey logarithmic bounds returned the above and the He–Wigderson general upper/conditional lower bound, family 170 and related literature. The particular scheduled-domain transfer was not located. Neither these searches nor a targeted scan of the repository establish definitive priority.
- The new theorem saves powers of log t relative to the direct flag-overlay benchmark, not necessarily relative to every published special-case bound. It does not solve the sharp logarithmic-exponent problem for several large fixed clique sizes. No peer review or formal verification is claimed.
