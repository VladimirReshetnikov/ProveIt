# Spectrahedral universality in Euclidean Ramsey theory

Research note, December 2, 2026.

## Main result

Assume the finite Euclidean Ramsey tensor classification in OpenAI Math family 172, as requested. Every nonzero pointed spectrahedral cone defined by real algebraic data is linearly isomorphic to the closure of the positive-definite Ramsey metric cone of some full-span finite spherical configuration. Its relative interior corresponds exactly to positive-definite metrics making the configuration Ramsey. The construction strengthens the ProveIt catalog's earlier polyhedral universality theorem and handles non-strictly feasible pencils via facial reduction.

The more explicit theorem takes arbitrary algebraic symmetric n-by-n matrices A_i. It constructs a finite configuration in dimension 3n^2, with O(n^4 + q n^2) points, whose spherical metrics are H tensor I_(3n) for H positive definite and whose Ramsey metrics are exactly those additionally satisfying trace(A_i H)=0 for all i. The coordinates lie in K(t), where K is a finite real number field and t is any real transcendental number. For rational constraint matrices a second construction works over Q(t) in dimension 12n^2. A proper nonpolyhedral example realizes the 3-by-3 correlation elliptope, using at most 832 points in 27 dimensions.

## Files

- `paper.tex` and `paper.pdf`: complete written proofs (10-page PDF).
- `verify.py`: modular anchor rank checks, exact finite averaging checks, symbolic mixed Gram and rational factor tests, elliptope identities.
- `verification.txt`: actual output of the checks.
- `SOURCES.md`: source provenance, scope, and proof dependencies.
- `Makefile`, `requirements.txt`, `SHA256SUMS`: reproduction and integrity.

## Reproduce

```
sha256sum -c SHA256SUMS
python3 -m pip install -r requirements.txt
make verify
make -B paper.pdf
```

A standard TeX Live distribution with AMS packages, lmodern, microtype, booktabs, geometry, xcolor, hyperref and fancyhdr suffices. Checks use exact integers and SymPy algebraic arithmetic; modular nonzero minors certify rational nonvanishing. The finite checks supplement the written proof, not formal verification of its general claims. The SHA256 manifest records the original delivered bytes; rebuilding may change PDF metadata.

## Scope

The only nonclassical Ramsey theorem used is family 172, assumed true rather than independently proved. The facial reduction uses classical real closed field quantifier elimination, and the rational-function variant uses the four-square theorem. No new Lean formalization, independent peer review or exhaustive priority search is claimed. Arbitrary transcendental coefficient pencils and the Ramsey status of singular boundary projections are not settled. No repository files were modified.
