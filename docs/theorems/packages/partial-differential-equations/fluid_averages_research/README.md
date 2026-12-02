# Undecidable, convergent Lagrangian time averages in one smooth forced Navier–Stokes flow

Research note, December 1, 2026.

## Contents
- `fluid_averages.tex` — complete human-readable mathematical proof, source attribution, scope, and further research questions.
- `fluid_averages.pdf` — compiled manuscript.
- `check_recorder.py` — exact-arithmetic finite tests for a toy instance of the persistent-flag reversible compiler, radix branch images and ensemble decoding. Standard library only; not a Lean proof, PDE simulation, or verification of the universal interpreter.
- `checks.txt` — actual output of the test script.
- `SOURCES.md` — source dependencies and GitHub blob hashes.

## Reproduce
Run `pdflatex -interaction=nonstopmode -halt-on-error fluid_averages.tex` twice; run `python3 check_recorder.py` to repeat the finite checks.

## Claims
For any fixed positive computable viscosity and any prescribed finite C^k smallness tolerance, construct a single eventually stationary smooth solenoidal force and unique classical solution from zero initial velocity on the flat 3-torus. A single smooth observable has convergent Lagrangian averages 0 or 1 at a computable sequence of rational initial labels on one coordinate line, equal to the corresponding halting bits. A computable atomic probability distribution yields a convergent ensemble average of Turing degree 0'. A further arithmetic corollary invokes the single-fold Diophantine representation theorem.

The report is a constructive extension under the user's instruction to accept the supplied repository results. It does not assert historical priority, a Lean-verified proof of the extension, a noncomputable equilibrium, unforced Navier–Stokes universality on the flat torus, or an absolutely continuous initial ensemble. No repository was modified.
