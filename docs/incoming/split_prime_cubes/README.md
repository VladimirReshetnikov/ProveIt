# Prime-polynomial Hilbert cubes of completely split primes

Research note, 1 December 2026.

- `paper.tex`: complete LaTeX manuscript, including proofs, precise assumptions, references, and limitations.
- `paper.pdf`: compiled manuscript.
- `examples.py`: independent finite-witness search and verification, Python standard library only.
- `examples.jsonl`: exact examples produced by the script.

Build with `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice.
Reproduce the finite examples with `python3 examples.py`; compare to `examples.jsonl`.

The transfer theorems take the AxiomMath Dedekind ERH and the OpenAI prime-intersective power-saving theorem as accepted inputs, with the OpenAI quasipolynomial progression bound used only for the mixed grids. The Grenié–Molteni smoothed formula is a classical GRH-conditional theorem. The finite checks are not formal or numerical proofs of the asymptotic statements. No Lean certification or exhaustive literature-priority check is claimed. No repository was modified.
