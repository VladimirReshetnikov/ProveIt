# Subexponential honest provers for dense model counting

Research packet, 2 December 2026. The sole nonclassical imported premise is AF-E01 (the uniform bounded-width exact CNF-counting theorem). The manuscript proves the reductions and protocol properties conditional on that premise.

## Contents

- `paper.tex` / `paper.pdf`: full statement, proof, applications, related work, and limitations.
- `verify.py`: standalone Python 3 reference implementation of the modular digit-histogram CNF compiler (with a small-instance DPLL counter), finite-field residual-scope grouping, interpolation checks, and signed AND/OR compilation.
- `verification.json`: actual reproducible finite-test results from running the reference implementation.
- `sources.md`: repository snapshot, blob IDs, and related literature.
- `Makefile`: build and test commands.
- `SHA256SUMS`: integrity checks for the delivered files.

## Main bounds

For a fixed alphabet, arbitrary dense binary hard constraints, and a linear number of fixed-arity soft factors, with polynomial input length, honest-prover bit time is

`poly(L) * 2^O(N (log log N)^3 / sqrt(log N))`.

The verifier is polynomial-time, the proof is public-coin with perfect completeness and error less than 1/4, and the integer claim is fixed before the prime is chosen. The growing-alphabet extension gives a subexponential-in-sites bound for `log q = o((log N)^(1/6)/(log log N)^(1/3))` under polynomial input length. The general parameter is the maximum number of distinct residual hard-factor scopes at a cut of a supplied variable order, plus the number of sites and soft factors. Signed gate compilation extends the bound to linear-gate unbounded-fan-in AND/OR circuits of arbitrary wire density and linear-clause arbitrary-width CNFs.

## Reproduce

```sh
python3 verify.py
make pdf
sha256sum -c SHA256SUMS
```

`make pdf` requires a standard LaTeX installation with `amsmath`, `amsthm`, `booktabs`, `microtype`, `lmodern`, `hyperref`, and `enumitem`. Rebuilding the PDF may alter timestamp-dependent PDF bytes, so verify hashes before rebuilding. No third-party Python dependencies are required.

The finite experiments use small exact instances; they do not implement or verify AF-E01, measure the asymptotic speedup, or constitute a formal Lean proof. The manuscript is a research derivation, not an independent certification of the upstream catalog. It does not establish historical priority or solve general dense #3SAT. The related sparse-prover paper is explicitly credited. The supplied order and explicit input model are part of the theorem.
