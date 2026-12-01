# Subexponential exact permanents and hafnians of sparse-plus-low-rank matrices

Research note dated 2026-12-01.

- `main.tex`: complete LaTeX manuscript, definitions, explicit upstream premise, proofs, complexity audit, examples, limitations and references.
- `main.pdf`: compiled manuscript.
- `verify.py`: Python 3 standard-library implementation of the finite reductions. Tests use a deliberately exhaustive tensor/clique backend; they do not implement or test the upstream fast algorithm. Run `python3 verify.py`.
- `verification.txt`: output of the executed checks (215 checks, deterministic seed 20261201).
- `sources.md`: provenance and scope of source inspection.

Build the manuscript with `pdflatex main.tex` (repeat until references stabilize) or `latexmk -pdf main.tex`.

## Main bound

For a supplied rational decomposition `A = S + U V^T`, the deterministic exact permanent has bit time

    poly(L) * 2^O(beta/sqrt(log(2+beta)) + r*log(2+n/r))

where beta is the cycle rank of the bipartite support of S and r is the number of columns of U,V. The rank term is zero at r=0. The symmetric hafnian has the analogous result for `A = S + U C U^T`. The only nonclassical premise is the uniform clique-contraction theorem from the Anthropic ETH project (Theorems A(b), B and D(b)). The extension is a mathematical proof conditional on this premise, not an independent Lean formalization or verified implementation of the fast backend. Novelty is provisional, not a priority claim. The decomposition must be supplied.
