# Small primes distinguish number fields in prescribed progressions

Research note, 30 November 2026.

## Contents

- `paper.tex`: complete LaTeX source, including the proof of the uniform smoothed prime estimate and all mathematical arguments.
- `paper.pdf`: compiled ten-page manuscript.
- `check_examples.py`: standard-library Python 3.8+ script checking finite-group coset moments and modular root counts for two quadratic fields.
- `check_examples.log`: actual output of the script.
- `sources.md`: source snapshot information, prior art, and verification status.

## Build / reproduce

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
python3 check_examples.py
```

## Main result

For totally real or CM fields K,L, let N be the sum of their degrees, D the product of their absolute field discriminants, and B any positive integer divisible by all primes dividing D. Fix a reduced residue class a modulo q. Set

    U = 2 N log D + N^2 log(3q) + N log B
    X = (2,000,000 phi(q) U)^2.

Assuming the repository's norm-twist ERH theorem, either the degree-one prime counts agree at every good prime in the class, or there is a distinguishing prime in every interval (x/2,x) for x >= X, with a quantitative abundance bound. The argument extends to integer polynomial identities in prime-root counts. The numerical constant is deliberately conservative. It proves a polynomial cutoff, not a practical implementation at that enormous cutoff.

## Status

This is a mathematical deduction under the user's requested assumption about the cited source theorems. The paper gives a classical proof, not a Lean formalization. The code checks finite examples, not the analytic estimates or the general theorem. The novelty claim is limited to the proposed effective progression-local extension and its formulation in terms of the original fields, together with the polynomial-identity generalization; priority has not been established exhaustively. The unrestricted density theorem was already proved by Jiong Yang in 2026.
