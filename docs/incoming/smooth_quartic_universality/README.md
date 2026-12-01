# Computational universality in locally soluble, smooth geometrically rational quartics

Research note dated 2026-11-30. The new transfer theorem assumes OpenAI Math Release family 242 (the single-fold Diophantine representation theorem) as requested. It does not assert independent verification of the upstream theorem or priority of the combined result.

## Files
- `paper.tex` — complete LaTeX manuscript and references.
- `paper.pdf` — compiled 10-page manuscript.
- `construction.py` — exact symbolic downstream compiler, regularization and padding algorithms, plus a reproducible self-test.
- `verification.txt` — actual self-test output.

## Reproduce
Use Python 3 and SymPy (tested with 1.14.0): `python construction.py`.
Build with `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` (repeat until references stabilize).

The compiler accepts an integer source polynomial, and the regularization algorithm terminates mathematically but need not be practical for a large polynomial. No explicit universal single-fold polynomial was supplied by the inspected statement, so there is no numerical universal variable bound or expanded universal instance in this archive. The test uses a decidable stand-in and a separate exact regular-value example; it is not a formal proof or verification of the upstream result.

The ordinary-integer construction guarantees finite fibers and a unique projected witness, not a unique complete integer point. The nonnegative-integer construction has the exact single-fold property. The geometry concerns affine characteristic-zero varieties. The two rational sections ensure everywhere-local integral solvability and nonsingularity at those sections, not smooth reduction at every point. No rationality over Q or smooth projective closure is claimed.
