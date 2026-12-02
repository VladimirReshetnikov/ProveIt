# Almost-complete packings by growing polynomial-difference grids

Research deduction, December 1, 2026.

## Files

- `prime_constellations.tex`: complete self-contained LaTeX manuscript, with imported results stated explicitly and references.
- `prime_constellations.pdf`: compiled manuscript (9 pages).
- `verify_examples.py`: standard-library Python finite checks and a bounded witness search.
- `examples.json`: verified finite prime grids and check counts.
- `verification.txt`: captured stdout from the finite checks, including the unsuccessful heuristic search.
- `sources.md`: source locations and the GitHub blob hashes of the inspected theorem declarations and documentation.

## Build and check

Run `pdflatex -interaction=nonstopmode -halt-on-error prime_constellations.tex` twice. A standard TeX Live installation with AMS packages, lmodern, microtype, hyperref, and booktabs suffices.

Run `python3 verify_examples.py` to reproduce the examples and finite checks. No external libraries are needed. The script is a sanity check, not a proof of the asymptotic statements, and a failed heuristic search is not an exhaustive absence certificate.

## Status

The new deductions are conditional on the correctness of the upstream results as requested. The two quantitative OpenAI inputs are stronger than the scopes of their documented Lean comparators. AxiomMath's ERH claims depend on its three named literature inputs. Anthropic's repository was reviewed but contributes no logical input to this particular proof. The deductions are supplied as a classical mathematical proof; they have not been independently peer-reviewed or formally checked in Lean, and novelty relative to all prior research is not certified. The exponent constants are existential rather than numerical. No repository was modified.
