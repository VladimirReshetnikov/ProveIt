# The sharp complexity classification of rational matrix invariants

Research note, 2 December 2026.

**Read `paper.pdf` first.** The theorem classifies every fixed rational expression in traces of matrix words over a characteristic-zero field. The exponent is 0, 1, 2, or 9/4 according to the highest essential trace-word length (0, 1, 2, or at least 3). It holds for unrestricted matrices, symmetric matrices, and symmetric zero-diagonal matrices; the latter omit length-one words. For real inputs it also holds as a lower bound on every nonempty open domain of definition for exact bounded-arity smooth computation trees. In particular it applies to correlations with positive off-diagonal entries arbitrarily close to identity.

The high-tier numerical exponent assumes the catalog's 379.6 finite-size matrix multiplication border-rank lower bound and upper exponent. The derivation, stable trace independence, and reductions are proved in the manuscript. The lower three tiers are unconditional. The upper exponent is an infimum, not a claim of an endpoint O(N^(9/4)) algorithm. No uniform bit-time or numerical approximation hardness claim is made.

## Files

- `paper.tex`, `paper.pdf`: complete mathematical derivation, examples, related work, limitations and research questions (9 pages).
- `verify.py`, `verification.json`: standard-library exact rational squarefree-jet checker and recorded output, 5,412 passing finite checks.
- `SOURCES.md`: source paths, pinned identifiers, and comparison scope.
- `PROOF_AUDIT.md`: proof-critical checks and limitations.
- `Makefile`, `SHA256SUMS`: reproduction and integrity.

## Reproduce

Python 3.8+ and pdfLaTeX with AMS, Latin Modern, geometry, microtype, fancyhdr, enumitem, booktabs, and hyperref are sufficient.

```sh
sha256sum -c SHA256SUMS
make verify
make pdf
```

The code checks exact finite combinatorial identities and rational jet evaluations; it does not implement the assumed fast matrix multiplication algorithms or test asymptotic performance. Neither the imported theorem nor the new derivation was machine-formalized or independently peer-reviewed in this work. A targeted literature and catalog comparison was performed, not an exhaustive priority search. No GitHub files were changed.
