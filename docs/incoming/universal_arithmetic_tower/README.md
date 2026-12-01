# A universal multiquadratic tower

Research note, 1 December 2026. The theorem is conditional on the repository
results accepted by the requester, not on an independent formal verification.

## Files
- `tower.tex` / `tower.pdf`: complete mathematical argument and source citations.
- `verify_character_algebra.py` / `verification.txt`: dependency-free exact finite
  tests of the sign recurrence, every small character subspace, rank offsets,
  real/imaginary dichotomy, and height-bound coefficient arithmetic.
- `construction_algorithm.md`: algorithmic specification (not a fast implementation).
- `source_audit.md`: exact input locations and the extent of the novelty search.

Build with `pdflatex -halt-on-error tower.tex` twice. Run the finite tests with
`python3 verify_character_algebra.py` (Python 3.10+). The mathematical proof is
independent of the finite tests. No actual tower generators were computed and
no Lean certificate is claimed. The proof establishes termination of a search
using rigorous modular L-value nonvanishing, not a practical complexity bound.
