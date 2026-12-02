# A Gaussian–Gumbel transition in repeated prime splitting

Research note, 2026-12-01. Assumes the cited ProveIt and web catalog inputs correct, as requested. The new result is a candidate arithmetic extension, not a claim of independently verified research priority or resolution of a famous conjecture.

- `repeated_prime_splitting.tex` and `repeated_prime_splitting.pdf`: manuscript and compiled PDF.
- `phase_diagram.pdf`: reproducible figure included in the manuscript.
- `verify.py`, `numerical_checks.csv`, `verification.txt`: finite numerical checks of the comparison model, not a proof checker or a finite-height field simulation.
- `source_manifest.json`: exact repository blob SHAs, dependencies and literature references.
- `build.sh`, `requirements.txt`: reproduction instructions and Python dependencies.

The new proof gives a strong reduction to the all-identity pattern and r one-double-transposition patterns; the repetition threshold is `1/(2-log(3)) = 1.1094005248...`. It proves Gumbel, Gaussian and critical two-scale laws, including fixed-order moment convergence in the logarithmic repetition regime. It does not assert a joint r,T limit, a full formalization, or fine-scale prime-magnitude fluctuations.

Run `python -m pip install -r requirements.txt` if needed, then `bash build.sh` in this directory (requires `pdflatex`). The manuscript can be rebuilt directly with `pdflatex` twice using the supplied figure.
