# One many-particle overlap retains rectangular matrix multiplication complexity

Research note, December 3, 2026. **Start with `paper.pdf` (10 pages).**

## Result

For a fixed tensor order k >= 2, any fixed nonzero real group-algebra element of S_k acting on the tensor slots, and a batch of B = Theta(n^rho) copies, the sharp arithmetic exponent of the induced matrix action, one overlap, or one same-state return amplitude is

    E(k,rho) = k + rho + 1/(4(k-1+rho)).

The lower bounds hold on every nonempty relatively open subset of the matrix/state promise, including variable matrices in SO(n), and real symmetric fixed-spectrum matrices with two distinct eigenvalues of linear multiplicity. The input states can be constrained to be unit vectors in the full batch direct sum. In particular, the probability of an arbitrary dense normalized bosonic or fermionic state surviving a rank-half orthogonal projector has the same exponent. Squared real overlaps and returns are included. The eigenvalue gap may tend to zero arbitrarily fast.

The exponent assumes the exact rectangular matrix-multiplication theorem recorded in the `web` catalog (families 107 and 379). The finite-shape border-rank transfer is proved without that numerical premise. The reduction is in the nonuniform exact real scalar model, including fixed-bounded-arity C^3 gates and comparisons for the lower bound. Upper bounds have arbitrary positive exponent slack. No bit complexity, approximate simulation, fixed-matrix preprocessing, or compact-state lower bound is claimed.

## Archive contents

- `paper.tex`, `paper.pdf`: complete proofs, references, significance and open questions.
- `verify.py`, `verification.json`: standard-library, exact integer and rational identity checks with fixed seed. 7,321 checks passed.
- `SOURCES.md`: upstream premise, exact blob identifiers from GitHub, and comparison scope.
- `PROOF_AUDIT.md`: critical steps, dependence, and limitations.
- `Makefile`, `SHA256SUMS`: reproduction and integrity.

## Reproduce

```sh
sha256sum -c SHA256SUMS
make verify
make pdf
```

Python 3.8+ and a standard pdfLaTeX installation (AMS, Latin Modern, geometry, microtype, enumitem, booktabs, xcolor, fancyhdr, hyperref) suffice. PDF metadata can differ on rebuilding; check hashes before regenerating. The checker tests finite identities and does not verify the imported theorem, prove asymptotics computationally, or implement its fast multiplication algorithms.

## Status

The requested upstream results are taken as premises. This is a candidate new mathematical contribution with a written derivation, not a claim of worldwide publication priority, independent peer review, or proof-assistant verification. No changes were made to GitHub.
