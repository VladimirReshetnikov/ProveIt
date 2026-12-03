# Midpoint Inverse Forests

Research package, 2026-12-03. Online fully persistent inverse and determinant queries under entry updates of arbitrary historical nonsingular matrix versions.

**Main theorem:** Assuming the rectangular upper bounds stated in the ProveIt theorem catalog, a four-scale hierarchy achieves amortized update time O_epsilon(n^(21/16+epsilon)), worst-case inverse-entry query time O(n^(21/16)), constant-time determinant queries, and O(n^2+T n^(6/5)) retained space after T successful nonzero updates. An unconditional Strassen-based specialization is below exponent 1.82. The source catalog assumptions are distinct from the newly proved data-structure lemmas.

## Contents

- `paper.tex`, `paper.pdf`: complete manuscript, proofs, comparisons, scope, further research questions.
- `hierarchy.py`: general multi-scale exact reference over a prime field; naive multiplication and Gaussian inversion.
- `reference.py`: specialized two-scale reference and shared exact Gaussian oracle.
- `verify.py`, `verify_hierarchy.py`: deterministic differential tests including arbitrary branching, persistent replay, singular failures, exact charge checks and rational exponent verification.
- `verification.txt`, `hierarchy_verification.txt`: actual successful test runs.
- `sources.md`: repository/source inspection record and novelty limitations.
- `Makefile`: reproduction commands.

## Reproduce

Python 3.10+ (standard library only), and a LaTeX distribution with `latexmk` and `pdflatex`:

```sh
make verify
make pdf
```

The two test suites together performed 480,136 inverse-entry checks (including checkpoint checks in the general hierarchy), 3,951 accepted nonzero updates and 2,027 suffix rebases. The tests establish finite exact agreement; they are not a proof of asymptotic running time. This is a research prototype, not a production Durable7 port. Nonsingular versions only; no concurrent or confluent-persistence guarantee. The update bound is amortized across any branching history; it is not a worst-case latency claim. Retained space excludes temporary arithmetic workspace, separately bounded in the paper.
