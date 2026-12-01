# Source audit

Repository access was via GitHub connector, December 1, 2026. No repository changes were made.

## Primary input

- https://github.com/anthropics/formal-math/tree/main/eth
- Main branch commit observed: `487d55985d80f85f6b749248c513ec43eae38336`.
- `README.md` blob `3f0629d9ea71b866bfb52913c78a0309cddea0b1` is the top-level repository README (includes ETH and other formalizations). `eth/README.md` describes the tensor construction and counting bound.
- `eth/MainResults.lean` specifies the uniform counting theorem (not sufficient on its own for our transfer).
- `eth/proof/PaperIndex.lean` blob `feb17e702ea525781ea3bb4755c3a9d5223e79b5`. The relevant comments and aliases: `PaperIndex.cliquesOfAllLevelsInCountedOperations`, `PaperIndex.theRecursionMeetsTheHypothesis`, `PaperIndex.oneLog.PairsToBound.thetaOfThePairs`, `PaperIndex.oneLogFromLevels.QueryMachines.Bridge.pickOfFacts`. These describe the operation bound, state bound, rate e_l = O(1/sqrt(log K_l)), and computable level selection. The appendix B pieces use rho=1/sqrt(2); the level-size logarithm lies between x0*2^l and (3*x0+6)*2^l. The paper and Lean project are accepted as premises, not independently checked.

## Other repositories consulted

- https://github.com/openai/math/blob/main/CONTENTS.md (blob `7d4a8770643439016a70f23a4524d0ebacc78900`), families 108 (determinantal complexity), 113 (approximate perfect matching counts), 378 (counting SAT). No premise from these is needed.
- https://github.com/AxiomMath/erh-totally-real (README blob `45d32957cf2ea12564176713cbfa745dd514d4a5`): ERH for totally real fields and related cases, conditional on three published results; not used here.
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/incoming : listing inspected; contained binary research ZIPs, including `checkerboard-permanent.zip`. They were not unpacked, so duplication with that work or other unpublished notes cannot be ruled out.

## Related work searched

- Baitian Li, Counting Perfect Matchings and Hamiltonian Cycles Faster, ICALP 2026: https://doi.org/10.4230/LIPIcs.ICALP.2026.138
- Computing Sparse Permanents Faster: https://www.cs.columbia.edu/~atw12/papers/perm.pdf
- Low-rank, sparse and general hafnian algorithms in The Walrus: https://hafnian.readthedocs.io/en/latest/algorithms.html
- Barvinok, Gaussian integration / Wick pairing: https://sites.lsa.umich.edu/barvinok/wp-content/uploads/sites/1434/2025/05/foc.pdf

The low-rank moment method and classical graph kernel operations are not claimed new. The contribution is their combination with the uniform logarithmic-saving clique contraction, including the arbitrary-binary-weight bit bound and the simultaneous cycle-rank and low-rank parameters. The literature search was limited; priority is unverified.
