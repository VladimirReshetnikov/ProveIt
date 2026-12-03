# Instance-optimal multiplication in acyclic path algebras

Research note, December 2, 2026. Start with `paper.pdf` (10 pages).

## Result

The catalog's path-algebra paper gives a worst-case dimension–height law and an instance-specific upper bound using heavy-chain rectangular products. This extension proves that the latter list gives a matching instance-specific exponent. If D is the dimension, L = 1 + floor(log2 D), and Phi is the sum of the asymptotic ranks of the original rectangular blocks, then

    Omega(Phi / L^6) <= C(A) <= O_epsilon(D^epsilon Phi).

This structural statement uses classical asymptotic rank theory and does not require a numerical matrix-multiplication claim. Under the stipulated catalogued exact rectangular exponent and direct-sum formula, the lower loss improves to L^5. A grouped spectral certificate Psi estimates the asymptotic rank of the whole multiplication tensor within a factor O(L^3). The same exponent governs a scalar trilinear readout. The shape lists are computable in polynomial time in the binary quiver input size without enumerating paths.

A connected two-sided fan with h chain vertices and ceil(h^beta) leaves at each end (beta >= 1) has exact conditional exponent 1 + max(0,2-beta)^2/(8 beta) in D. Common-source chains with the same dimension and height scales have exponent 1 + 1/(8 beta). At beta=2 this is near-linear versus 17/16. These are formal arithmetic exponents, not bit-complexity or practical-runtime claims.

## Files

- `paper.tex`, `paper.pdf`: complete proof, dependency statements, comparison, and further questions.
- `predict.py`: compute the original and colored rectangular shape lists, D, H, and illustrative log Phi under the stipulated formula, without enumerating paths.
- `example.json`, `example_output.json`: sample graph and predictor output.
- `verify.py`, `verification.txt`: exact independent path-enumeration checks against the structural compiler, including all 1,024 ordered simple five-vertex DAGs and 240 random weighted multiquivers.
- `SOURCES.md`: source locations and retrieved blob hashes, scope and limitations.
- `Makefile`, `SHA256SUMS`: reproduction and integrity.

## Reproduce

Python 3.8+ (standard library only), and pdfLaTeX with common AMS, Latin Modern, geometry, hyperref and microtype packages.

```sh
sha256sum -c SHA256SUMS
python3 verify.py
python3 predict.py example.json
make pdf
```

The finite code checks the entire monomial support and coordinate restriction on small inputs, not the asymptotic rank theorem or the imported exponent. The numerical predictor uses floating point and is not a certified arbitrary-precision spectral optimizer. The proof is written mathematics, not machine-formalized. Worldwide novelty and peer-review status are not established. No changes were made to the source repository.
