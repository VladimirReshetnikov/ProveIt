# Formal arithmetic hardness on every expander

Research note, December 1, 2026.

## Result

An explicit characteristic-safe coefficient-extraction reduction from rooted cut polynomials on graphs with large clique minors to the directed Hamiltonian-cycle polynomial. With the accepted November 24 OpenAI lower bound this gives a lower bound of exp(Omega((log N)^2/(log log N)^2)) for truncated Zariski border circuits on every fixed-vertex-expansion graph. Anthropic's formal statement gives a weaker exact and Laurent-border bound, exp(Omega((log N)^(4/3))). For fixed q, a single exponent D <= N makes the same polynomial easy to evaluate in logarithmic space over every F_(q^j) for 1 <= j <= floor(sqrt(log_q N)). The OpenAI Ramanujan construction provides explicit bounded-degree examples.

## Contents

- `paper.tex`, `paper.pdf`: full proof, assumptions, applications, related work and limitations.
- `verify.py`: standard-library-only exact finite verification of the new identities.
- `verification.json`: recorded verification output.
- `example_m3.json`: integer energy and monomial-label certificate for a three-vertex tour.
- `SOURCE_NOTES.md`: source scope, precise Git blob IDs and novelty comparison.
- `Makefile`: reproducibility commands.
- `SHA256SUMS`: integrity hashes of the included files other than itself.

## Reproduce

Run `make verify` with Python 3.10 or later. Run `make pdf` with a TeX Live installation providing the standard packages in `paper.tex`. No network access is required for these commands. The PDF and recorded test output are already included.

The new proof is written mathematics, not a Lean formalization. The finite tests do not verify the imported asymptotic complexity theorems or the Ramanujan constructor. The strongest quantitative result assumes the manuscript's claimed theorem; the weaker bound uses the explicit Anthropic Lean statement. Novelty and priority remain unconfirmed. No repository was modified.
