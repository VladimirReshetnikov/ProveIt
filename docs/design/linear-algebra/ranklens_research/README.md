# RankLens: Sparse sensitivity in fully persistent linear algebra

Research manuscript, 3 December 2026. RankLens extends the rank-sensitive BranchRank interface with read-only hypothetical-edit queries, nearby-history subspace comparisons, and sparse linear-system forced-value queries. It uses an invertible completion with two randomized nullspace readout panels and a small rank-perturbation identity.

## Contents

- `paper.tex` — self-contained LaTeX manuscript (including bibliography and proofs).
- `paper.pdf` — compiled 13-page manuscript.
- `ranklens.py` — exact prime-field semantic reference implementation (standard library only).
- `verify.py` — seeded differential tests and rational exponent checks.
- `verification.txt` — recorded successful test run.
- `sources.md` — source provenance and survey boundary.
- `Makefile` — build and verification commands.
- `SHA256SUMS` — integrity manifest for the above files.

## Reproduce

Run `python3 verify.py` with Python 3.10 or newer. No third-party Python packages are needed. The test script uses independent modular elimination for its oracles. Run `make` with a standard TeX Live installation to regenerate the manuscript (two `pdflatex` passes). Run `sha256sum -c SHA256SUMS` before rebuilding to verify the delivered bytes.

## Result and limitations

For the assumed rectangular multiplication law, the real-time profile has worst-case soft-O(R^1.30992+epsilon) entry updates, constant-time rank and fork, and soft-O(min(R^(9/4+epsilon), (s+1)^2 R^(1.30992+epsilon))) local sensitivity and pair queries, where R is a promised rank cap and s is the number of hypothetical changes or historical edit-tree distance. The compact and query-intensive alternatives are specified in the paper. The improvement is relative to the documented static pair routine of BranchRank, not a general lower bound or an assertion of world priority. The randomized correctness theorem requires a specified operation horizon and an adversary that cannot inspect the hidden randomness or implementation side channels. Initialization includes the ambient sketch maps. The reference uses dense immutable inverses and elementary elimination; it validates semantics rather than implementing the imported fast kernels or demonstrating their running times. The sparse adapter test is a small collision-free example, not an empirical proof of the probability bounds.

The upstream claims are adopted under the research premise, not independently formalized or verified. No GitHub repository was modified.
