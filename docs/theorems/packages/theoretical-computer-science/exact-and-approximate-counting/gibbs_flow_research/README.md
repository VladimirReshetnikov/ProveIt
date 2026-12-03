# Gibbs partition functions of binary-capacity integer flows

Research note, 3 December 2026.

The paper proves a uniform randomized relative-approximation scheme for the normalized Gibbs partition function of integer flows with fixed balances, binary capacities, exact rational discrete-convex energy oracles, and binary rational inverse temperature. It proves approximate sampling to prescribed total variation as well. The only nonclassical premise needed is the catalogued cell-bounded contingency-table FPRAS (OpenAI 115.2), assumed correct as requested. This solves the fixed-balance subclass of an open direction in ProveIt's `submodular_flow_research` package, not the full variable-submodular-imbalance case.

## Files
- `paper.tex`, `paper.pdf`: complete mathematical manuscript and compiled PDF.
- `verify.py`, `verification.txt`: exact rational/finite enumeration checks, reference interpolation routine and two-arc compiler. The tests do not implement or independently verify the assumed FPRAS, optimization oracle machinery, or the complete asymptotic sampler.
- `SOURCES.md`: precise source and novelty ledger.
- `Makefile`: reproduction commands.
- `SHA256SUMS`: integrity hashes of the delivered snapshot.

## Reproduction

Requires Python 3.9+ (standard library) and standard TeX Live (pdfLaTeX, Latin Modern, AMS, geometry, microtype, booktabs, hyperref).

```sh
sha256sum -c SHA256SUMS
make verify
make pdf
```

The exact gadget identities are unconditional; the asymptotic counting and sampling claims are conditional on the source theorem. The report includes proof, quantitative error and bit-complexity bounds, applications, and further research questions. Bibliographic priority is not certified, no Lean formalization is provided, and no remote repository was modified. The algorithm returns a factored estimate using the exact minimum energy, since an ordinary rational representation of an extremely small unnormalized partition function can require exponentially many bits.
