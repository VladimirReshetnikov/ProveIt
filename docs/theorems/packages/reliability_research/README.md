# Arithmetic hardness of highly reliable cubic networks

Research packet — 2026-12-01.

## Contents
- `paper.tex`: complete LaTeX manuscript, including proofs, exact dependency statements and references.
- `paper.pdf`: compiled 12-page manuscript.
- `verify.py`: standalone finite sanity checks, using only Python's standard library.
- `verification.txt`: output of the executed checks.
- `sources.md`: source and dependency audit.

Build the PDF with `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` (repeat to settle cross-references). Run the tests with `python3 verify.py`.

## Results and caveats
Under the accepted Anthropic Hamiltonian-cycle lower bound, the multivariate residual node reliability polynomials of an explicit family of connected cubic bipartite logarithmic-girth graphs require superpolynomial arithmetic and Laurent-series border circuit size: N^{Omega((log N)^{1/3})}. This includes characteristic two and exact real computation on arbitrarily high-reliability open probability boxes. A separate exact counting and survivor-count profile theorem uses the accepted ProveIt ring-valued Boolean-contraction input, with the other input probabilities fixed at a specified boundary face.

The new transfer proofs are mathematical arguments, not Lean-verified proofs. The source lower bounds and contraction theorem are assumptions as requested. The checks are small-instance sanity checks only; the gigantic asymptotic cap construction was not fully instantiated. The real error gap is qualitative, not quantitative. No claim of exhaustive priority or a general bit-complexity lower bound is made. The AxiomMath result was reviewed but is not required for this topic.
