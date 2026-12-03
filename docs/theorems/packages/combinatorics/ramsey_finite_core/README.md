# Finite cores and maximal Euclidean Ramsey families

Research manuscript — December 2, 2026.

The manuscript assumes OpenAI Math family 172 (the finite Euclidean Ramsey tensor classification). It proves countability and finite algebraic cores for all finitely Ramsey subsets of finite-dimensional Euclidean spaces, cardinal-preserving anti-Ramsey extraction, a finite-rank closure and maximal-extension theorem, and an exact five-anchor characterization of finitely Ramsey circle families. An explicit quadratic pencil shows five is sharp even for infinite families. The row-spanning core bound is sharp using the imported ProveIt Helly theorem; no optimality is claimed for the algebraic-generator size or the extraction bound.

## Files and reproduction

- `paper.tex` / `paper.pdf`: complete manuscript and compiled PDF.
- `verify.py` / `verification.txt`: exact symbolic checks of the explicit pencil, cross-ratio derivative, diagonal factorization, and rank example.
- `SOURCES.md`: source inventory, imported assumptions, and priority caveat.
- `requirements.txt`, `Makefile`, `SHA256SUMS`: reproducibility and integrity.

With Python 3 and SymPy, and a standard TeX Live installation:

```
sha256sum -c SHA256SUMS
python3 -m pip install -r requirements.txt
make verify
make paper.pdf
```

Run with assertions enabled. The script checks finite identities, not the general mathematical arguments. The manuscript uses the accepted tensor criterion as a premise; it is not a new Lean verification. No claims of exhaustive novelty, peer review, or resolution of a named open problem. No GitHub files were changed.
