# Adaptive rank-sensitive contraction

Start with `paper.pdf` (11 pages). Research note, 2 December 2026.

## Results

Let `s` be the sum of ceiling binary logarithms of surviving interaction ranks, `D` the maximum ceiling binary logarithm of the surviving domain sizes (at least 1), and `L` the explicit binary input length.

1. **Adaptive time bound:** exact rational partition functions in `L^O(1) 2^O(s/sqrt(log2(2+s/D)))`, conditional on the accepted Anthropic clique interface. Thus `D <= O(s^(1-delta))` for any fixed `delta > 0` gives the full `s/sqrt(log s)` exponent, with no maximum-degree restriction. The finer profile minimizes over allowed clique levels and branches on the cheaper of spins or rank labels.
2. **Polynomial workspace:** conditional on the catalogued precision-extension lemma, the exact rational answer, with arbitrary bit precision, takes `L^O(1) 2^O(s/sqrt(log2(2+s)) + C_*)` time and polynomial space. Here `C_*` counts only expensive high-degree sites after spin-copy splitting. In particular `D=O(s^0.9)` suffices for the full exponent in polynomial space.
3. **Marginal barrier:** unconditionally, one exact original-site marginal is #P-hard under a one-query metric reduction even when weights are strictly positive rationals, all edge ranks are two, domains have at most eight states, maximum degree is three, the partition function is one, and a valid elimination schedule leaves an empty core. Exact sampling is polynomial-time in the constructed examples. This concerns a supplied order, not every tie-breaking rule.

## Reproduction

- `paper.tex`, `paper.pdf`: proofs, explicit dependencies, comparison of guarantees, limitations and research questions.
- `verify.py`, `verification.txt`: seeded exact finite checks and actual output. Tests use enumeration, **not** implementations or benchmarks of the fast imported contraction routines.
- `SOURCES.md`: repository snapshot and dependency audit; related prior work.
- `Makefile`: PDF and test targets.
- `SHA256SUMS`: integrity hashes of files in this packet.

Requires Python 3.9+ (standard library only) and pdfLaTeX with standard AMS, Latin Modern, geometry, xcolor, microtype, hyperref, enumitem and fancyhdr packages.

```sh
sha256sum -c SHA256SUMS
make verify
make pdf
```

The proofs assume the specifically stated upstream results as requested. No Lean formalization, independent upstream verification, practical speed benchmark or worldwide priority claim is made. The adaptive time theorem does not claim polynomial space in its entire regime. No GitHub files were changed.
