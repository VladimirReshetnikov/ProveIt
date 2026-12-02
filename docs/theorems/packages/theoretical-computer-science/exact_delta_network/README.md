# Exact-budget feasibility in projected linear delta-matroid networks

Research archive, December 2, 2026.

## Main theorem

Assuming the characteristic-zero quantitative PIT results catalogued in ProveIt, an arbitrary loopless multigraph with rational skew-matrix constraints at vertices (twisted incidence bits, mandatory indices, optional projected indices) has deterministic exact resource-budget feasibility, witness recovery, and complete attainable-budget profiling in time

    exp(exp(O(sqrt(log N) * log log(N+4)))) = 2^(N^o(1)),

where N is input bit length plus the order of the finite abelian resource group (plus 2). The weaker imported bound gives exp(exp(O((log N)^(3/4)))). Fixed-dimensional polynomially bounded signed integer budgets are included, as are exact common independent sets/bases of two rational linear matroids, exact matroid parity, exact constrained matching, and arbitrary local matroid networks. An explicit algebraic number field extension is proved. Distinct edge assignments can be listed with the same asymptotic delay.

The key is a globally tagged Pfaffian with a linear-size auxiliary parity chain. Each satisfying assignment together with its local projection witnesses corresponds to exactly one nonzero tagged monomial. Local numerical cancellations remain intact. This is a support theorem, not an exact counting or sampling theorem.

## Files

- `paper.tex`, `paper.pdf`: full mathematical proof, complexity audit, applications, limitations, references and further questions.
- `verify.py`: small-instance reference implementation, independent exact determinant oracle, tagged Pfaffian expansion, pinning checks, and parity-chain checks.
- `verification.json`: actual test output. 300 random networks, 870 pinning checks, 60 matroid cases, 300 complete-vs-chain pool comparisons, 1,023 exhaustive terminal patterns, and 3 explicit cases passed.
- `SOURCES.md`: repository provenance, inspected sources, assumed premises, and novelty review scope.
- `Makefile`: reproducibility commands.
- `SHA256SUMS`: archive integrity checks.

## Reproduce

Python 3.10+ (standard library only) and a conventional pdfLaTeX installation are sufficient.

    sha256sum -c SHA256SUMS
    make verify
    make pdf

The reference code is deliberately exponential and is not an implementation of the imported fast PIT. Rebuilding the PDF can change its byte hash. No new Lean proof or independent audit of the upstream claims is supplied. Novelty is provisional. No GitHub modifications were made.
