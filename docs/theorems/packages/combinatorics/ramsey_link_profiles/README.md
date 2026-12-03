# Ramsey graphs with prescribed clique-link budgets

Research note, 2 December 2026. The paper proves a joint local/global Ramsey phase diagram at sharp logarithmic exponent, and a chordal subgraph counting law for every near-optimal off-diagonal Ramsey witness. The catalog's family 170 lower bounds are assumed correct, as requested. The structural implication is classical conditional on the existence of graphs at that order.

## Files
- `paper.tex`, `paper.pdf`: complete theorem statements and proofs (LaTeX and compiled PDF).
- `SOURCES.md`: source provenance, precise dependencies, and limited prior-art comparison.
- `proof_audit.md`: proof obligations and limits.
- `verify.py`, `verification.txt`: finite regression checks and actual output.
- `Makefile`, `SHA256SUMS`: build and integrity instructions.

Reproduce with Python 3.10+ (standard library only) and pdfLaTeX with Latin Modern, AMS, mathtools, booktabs, microtype, geometry, xcolor, and hyperref. No network is needed for these steps.

```
sha256sum -c SHA256SUMS
python3 verify.py
make -B paper.pdf
```

The finite checks are not an asymptotic proof or a Lean formalization. The LaTeX proof is the mathematical deliverable. The theorem identifies powers of t and log t in its stated regime, not leading constants or subpolynomial budget regimes. Historical novelty remains provisional.
