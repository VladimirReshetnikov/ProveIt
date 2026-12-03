# A larger adaptive obstruction window for sparse arithmetic Ramsey theory

Research note, 2 December 2026.

**Main result.** For fixed k >= 3, a Bernoulli sample R of [N] at probability p <= N^(-1/(2k-3)) (log N)^(-4k-8), with pN tending to infinity, admits with high probability a triangle-free graph hitting every k-term AP on a subset of R of relative size 1-o(1). This is a flexible-pair improvement over the `2/(3k-4)` adaptive exponent in ProveIt's `ramsey_quantifier_gap` package. The quantitative fixed-graph theorem from that package, using family 159 of the web catalog, implies the opposite fixed-graph conclusion up to exponent `1/(k-1)` and an extended weighted recurrence separation.

Contents:
- `paper.pdf`: compiled research manuscript, including complete arguments and the exceptional finite calculation.
- `paper.tex`: standalone LaTeX source.
- `verify.py`: exact rational exceptional-case checks and small-instance peeling tests (Python 3, standard library only).
- `verification.txt`: actual output of the checker.
- `SOURCES.md`: retrieved source record and precise dependency/priority qualifications.
- `Makefile`: rebuild and recheck.

Run `make verify` and `make paper.pdf`. The proof is mathematical, apart from the explicit finite rational enumeration in the four-term sublemma. The new asymptotic adaptive obstruction is unconditional; the quantitative positive side assumes the catalog input, as requested. The exact adaptive transition, optimal logarithmic loss, independent proof verification, and historical priority are not resolved. No Lean formalization or GitHub modification was performed.
