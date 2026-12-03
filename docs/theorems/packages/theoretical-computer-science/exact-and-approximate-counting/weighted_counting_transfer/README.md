# Exact weighted counting without a weight-bit blowup

Research note, 1 December 2026. The sole nonclassical premise is AF-E01, the uniform exact #CNF counting machine in the ProveIt web theorem catalog. The mathematical results are conditional on that premise, accepted as instructed; the reductions are proved in the paper.

For an n-variable bounded-width hard CNF and s bounded-arity explicitly listed rational-weight factors of total polynomial bit length, deterministic exact bit time is polynomial in the input length times

    2^O((n+s+16) (log log(n+s+16))^3 / sqrt(log(n+s+16))).

The hard CNF can be dense. The proof groups factors modulo small prime powers, selects the indices of their binary ones, and counts index-sum histograms with ordinary CNFs. A balanced adder has linear total auxiliary-bit cost in the grouped representation. The signed CRT reconstruction is exact. Applications include multivariate hard-core partition functions with arbitrary binary rational fugacities, joint additive-statistic profiles, exact weighted counting in explicitly presented finite fields (including large extensions), and exact marginal simulation and conditional sampling of Gaussian-rational circuits with arbitrarily many bounded-width diagonal CNF projectors. The latter exponent depends on the number of weighted local gates, not the number of projection clauses, provided the full description length is polynomial in the gate count. There is no inverse-success-probability overhead in conditional sampling.

## Files

- `paper.tex`, `paper.pdf`: complete proof, bit-complexity ledger, applications, related work, limitations, and research questions.
- `reference.py`: actual digit-index CNF compiler, adder constraints, slow exact DPLL oracle, CRT, rational/complex and finite-field interpolation, DIMACS exporter.
- `verify.py`, `verification.txt`: independent finite comparisons and recorded results.
- `example.cnf`, `example.txt`: an example base CNF and histogram explanation (append units to select a total).
- `SOURCES.md`: upstream statement and inspected repository paths; related work and scope.
- `Makefile`, `SHA256SUMS`: reproducibility and integrity.

## Reproduce

Python 3.8+ (standard library only), and a TeX distribution with pdfLaTeX, AMS, microtype, lmodern, hyperref, enumitem, booktabs.

```sh
sha256sum -c SHA256SUMS
python3 verify.py
make pdf
```

The `oracle` argument to `weighted` or `residue` has signature `(nvars, clauses) -> exact_integer`. To obtain the theoretical runtime, supply an implementation of the AF-E01 counting algorithm, with the normalization and source encoding described in the paper. The bundled `slow_count` routine is for small exact examples only. The tests check the finite reduction, not its asymptotic performance. No new Lean verification, exhaustive priority search, or independent verification of the underlying theorem is claimed. No changes to the GitHub repository were made.
