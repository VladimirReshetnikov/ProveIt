# Sharp Ramsey thresholds for independent rotations by confluence

Research note, December 2, 2026. The main results assume OpenAI Math family 172's tensor-field classification, as authorized by the task. The fixed-radius corollary also uses Pálvölgyi's radius theorem as cataloged by ProveIt.

## Main results

For k independent unit phases and positive algebraic weights, set Q = 2k² + 2k + 1. For 2 <= k <= 11, every sample of at most Q + 4k - 3 points is Ramsey, every arithmetic-progression sample of Q + 4k - 2 points is minimally non-Ramsey, and every sample of Q + 4k - 1 or more points is non-Ramsey. For k = 2 and 3 the maximum possible Ramsey sample has 19 and 35 points respectively. For both dimensions every interior deletion from a block of one more point is Ramsey. For k >= 11, the universal positive bound Q + 41 holds.

## Contents

- `paper.tex`, `paper.pdf`: complete 11-page manuscript, including tensor criteria, the new confluence method, polynomial interpolation, exact determinants and proof of the thresholds.
- `verify.py`: standalone, deterministic standard-library Python verifier. All arithmetic is exact modulo the explicitly checked prime 1,000,000,007. It verifies 10 pairs of additive determinants and all 52 interior-deletion ranks.
- `verification.txt`: actual output of a successful replay.
- `thresholds.csv`: machine-readable table of the main thresholds.
- `SOURCES.md`: source provenance and scope.
- `proof_audit.md`: critical proof obligations and unresolved questions.
- `Makefile`, `SHA256SUMS`: reproduction and integrity information.

## Reproduction

Run with Python 3.8 or newer (without `-O`, which disables assertions), and a TeX Live installation with Latin Modern and the packages named in the source.

```sh
sha256sum -c SHA256SUMS
make verify
make paper.pdf
```

The finite certificates are genuine nonvanishing certificates, not numerical experiments. The proof of the implications for arbitrary sampling sets is in the manuscript. No new Lean verification or independent check of the imported classification is claimed. The exact formula for the guaranteed threshold beyond k = 11 and the maximum threshold for k = 4 through 11 remain unresolved. Historical novelty is provisional. No repository files were changed.
