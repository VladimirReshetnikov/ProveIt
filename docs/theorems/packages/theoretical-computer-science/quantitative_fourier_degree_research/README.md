# Quantitative violations of the square-root Fourier degree bound

Research note, December 2, 2026.

## Main results

- Fixed-batch amplification: a single finite reporting rule and a single batch count generate observations with cell-degree bound B^k, variance at least (Ba)^k, and standardized fourth moment at most eight, for explicit constants B and a > 1.
- Joint dimension-degree lower envelope: for every 1 <= d <= n, the maximum signed singleton Fourier sum satisfies M(d,n) >= (1/6) sqrt(d) min(d^epsilon,(n/d)^kappa). An exact-degree version holds for d >= 3 with constant 1/24. Both exponents are explicitly positive.
- A polynomial dimension bound for a prescribed violation factor and an explicit (extremely small) improvement on the gate exponent in the existing biased-coin note.

The reporting cancellation originates in OpenAI family 192; this report develops the fixed quantitative transfer, uniform fourth-moment control, and two-parameter bounds. The proof does not require assuming the recent existence theorem once the reporting identities are proved: standard Berry–Esseen and elementary probability suffice. The constants are enormous; no practical-size counterexample, optimal exponent, Lean proof, or claim of established priority is supplied.

## Contents

- `paper.tex` / `paper.pdf`: full eight-page research note and compiled PDF.
- `checks.py` / `checks.txt`: exact rational tests of constants, a small finite reporting identity, and integral budget rules; recorded actual output.
- `sources.md`: source provenance and related-work comparison.
- `Makefile`: repeatable build and checks.

Run `make` with Python 3 and pdfLaTeX (standard AMS packages, lmodern, microtype, geometry, xcolor, fancyhdr, and hyperref). The checker intentionally never allocates the astronomical batch or full truth tables.
