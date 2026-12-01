# Diophantine universality on smooth quartics

Research note dated 2026-11-30.

## Contents

- `paper.tex` and `paper.pdf`: full mathematical proof (10 pages).
- `compiler.py`: exact SymPy implementation of the arithmetic-circuit-to-quartic transformation, smoothing tests and local 2-adic root lifting.
- `verify.py`: executable finite regression checks on explicit examples and toy polynomial families.
- `verification.txt`: actual output of those tests.
- `requirements.txt`: Python dependency.
- `SHA256SUMS`: file integrity manifest (excluding itself).

## Build and verify

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
python -m pip install -r requirements.txt
python verify.py
sha256sum -c SHA256SUMS
```

The integrity command checks the distributed bytes; rebuilding a PDF can change PDF metadata/bytes, so check integrity before rebuilding.

## Scope and dependencies

The geometric compiler and the ordinary undecidability consequence are independent of recent AI results. The finite-solution promise and unique nonnegative-solution promise, as well as the arithmetic-hierarchy universality results, use the single-fold Diophantine theorem reported in OpenAI's September 24, 2026 manuscript. Its repository scope note and Lean theorem entry were inspected through GitHub, but the complete Lean project was not built or independently checked for this note. No explicit universal single-fold polynomial is included; the code accepts a supplied polynomial and demonstrates the transformation on examples. The dimension is fixed by the source polynomial, but no concrete numerical dimension is claimed.

The two integer-domain constructions are separate: the nonnegative version preserves witnesses bijectively, whereas the signed-integer version uses four-square representations, preserving finiteness but not uniqueness. The generic fibers are smooth over Q and rational over Q(i); the entire integral models need not be smooth, and rationality over Q itself is not established.

The targeted literature search found related prior results on smooth integral-point undecidability and failures of the integral Brauer–Manin obstruction. Priority of the combined restrictions has not been established. This is a proof of a derived theorem, not an independently certified solution of a previously named open conjecture.
