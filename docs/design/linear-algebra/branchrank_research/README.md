# BranchRank

Research manuscript, 3 December 2026. A rank-sensitive fully persistent data structure for exact rank, historical rank distance, subspace join dimensions, and dynamic matching size.

## Main results

Assuming the formal rectangular multiplication bounds catalogued in ProveIt (OpenAI family 379), the real-time profile supports worst-case soft-O(R^(1.30992+epsilon)) entry additions from arbitrary historical versions, O(1) rank queries and forks, and soft-O(s0+R^(9/4+epsilon)+U R^(1.30992+epsilon)) retained space. The compact profile additionally uses BranchWood, giving amortized soft-O(R^(1.31+epsilon)) updates and soft-O(s0+R^2+U R^(37/31)) retained space. Here R is a known rank cap, s0 the number of initial sparse records, U the number of attempted updates. Both have soft-O(s0+R^(9/4+epsilon)) preprocessing. Pair mode supports exact rank distance and row/column-space join dimensions in O(R^(9/4+epsilon)) field operations. The bounds are for exact arithmetic; correctness is Monte Carlo with a simultaneous high-probability guarantee over a known update horizon and output-adaptive branching. All numeric rank estimates are one-sided lower bounds. The paper specifies the model, probability parameters, and limitations.

The improvement in the numerical exponent over the published 2026 dynamic-rank bound is conditional on the imported multiplication law, and does not imply a better exponent than every earlier algorithm retuned with that law. The distinctive contribution is the persistent rank-sensitive design, the nonsingular transition rule and shared cross-version sketch, with two time/space profiles. No unconditional world record or publication priority is claimed.

## Files

- `paper.tex`, `paper.pdf`: full paper, proofs and bibliography.
- `branchrank.py`: pure-Python semantic reference over prime fields, using a dense inverse backend rather than the fast imported kernels.
- `verify.py`, `verification.txt`: reproducible seeded tests, including branching histories, pair queries, rank/matching comparisons, forced failures and exact rational exponent certificates.
- `sources.md`: source inventory and provenance.
- `Makefile`: build and test commands.
- `SHA256SUMS`: SHA-256 checksums for the distributed files other than the manifest.

## Reproduce

Run `python3 verify.py` (Python 3.10+; standard library only), or `make test`. Recompile the manuscript with `make paper` (TeX Live, latexmk). Run `sha256sum -c SHA256SUMS` before rebuilding to verify the distributed bytes. The reference implementation illustrates the algebraic semantics and does not implement the imported asymptotic inverse backends; tests do not verify the claimed running-time exponents empirically. See the paper for the theoretical backend specifications and proofs.

No upstream repository has been modified.
