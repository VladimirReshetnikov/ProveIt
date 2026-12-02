# Simultaneous extremal prime splitting

Research packet — December 1, 2026.

The main result is a structural theorem for families of number fields that attain the minimum pairwise prime-discrepancy density, together with exact capacity theorems in the pair-minimal class. The key ingredients are the integral character root-clique classification, an elementary abelian normal subgroup and partial spread, a Pfaffian over a finite field, Warning's second theorem, and an explicit solvable group construction.

## Files

- `paper.tex`: complete LaTeX manuscript, including proofs, statements, scope, references, and further research questions.
- `paper.pdf`: compiled eight-page article.
- `verify.py`: standard-library-only Python checker of the finite permutation actions for ten small cases.
- `verification.json`, `verification.txt`: exact enumeration results (rational densities, kernel sizes, group orders, and joint splitting-count histograms).
- `sources.md`: repository inspection and external reference provenance.
- `SHA256SUMS`: integrity manifest.

## Reproduction

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
python3 verify.py
sha256sum -c SHA256SUMS
```

The verifier enumerates the group elements and their permutations, checks every fixed-count pair discrepancy and pair kernel intersection, and computes exact cycle-type discrepancies. It checks the binary full-type obstruction's explicit examples and the rank-one construction that repairs them. The checker is finite example verification, not a formal proof of the general theorems. The number-field existence arguments use classical solvable inverse Galois theory; no explicit number-field defining polynomials are furnished. The unrestricted optimum outside the stated regimes is open in this note. Historical novelty is not certified.
