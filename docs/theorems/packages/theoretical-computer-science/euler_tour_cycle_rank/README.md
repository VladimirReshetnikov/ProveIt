# Exact Euler-tour counting below the exponential barrier

Research note, 2026-12-02.

- `paper.tex` and `paper.pdf`: full proof of a conditional uniform exact counting bound in the cycle rank, removing maximum-degree dependence from the previously identified conditional Euler-tour algorithm. Also includes open trails, prefix counts, ranking/unranking, exact uniform sampling, and separate edge-parameter orientation and last-exit profiles.
- `verify.py`: independent small-instance exhaustive checks of the incidence gadget and chain compression, using a brute-force constrained-forest reference oracle. Python 3, standard library only. The test graph representation is loopless (the proof covers loops by subdivision); the code is not the imported asymptotic algorithm and does not verify the upstream theorem or the full proof mechanically.
- `verification.txt`: actual output of the deterministic seeded validation run.

Run `python3 verify.py` to reproduce the tests. Build the paper with `latexmk -pdf paper.tex` (or run `pdflatex paper.tex` twice).

## Premise and provenance

The required input is Theorem 1.1 of `docs/theorems/packages/theoretical-computer-science/degree_constrained_forests/forest.tex` in VladimirReshetnikov/ProveIt, inspected on December 2, 2026 via GitHub, blob `64dae1ac914db61fdad62dc500237c1f76230b51`. It assumes a Boolean tensor-contraction theorem from OpenAI's October 25, 2026 ETH manuscript. The proof here takes that theorem as true, as requested; it is a reduction, not an independent verification of the contraction theorem.

The `docs/theorems/RESULTS.md` internal index and `docs/theorems/web/README.md` web catalog were inspected, including the OpenAI family 378 statement (blob `734300dc2f30bd148ece70919487e8c6d89cd921`) and Anthropic AF-E01. The targeted prior-art search found Vaibhav Tulsyan, Hexagon 2611.00088v1 (2026-11-04). The candidate contribution is the degree-independent and cycle-rank bound; bounded-degree subexponential Euler-tour counting itself was already published there. No exhaustive priority search or Lean formalization was performed.
