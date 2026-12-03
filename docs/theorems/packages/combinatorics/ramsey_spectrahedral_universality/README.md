# Spectrahedral universality in Euclidean Ramsey theory

Research note, 2 December 2026.

## Main result

Assuming OpenAI Math family 172 (the tensor-field classification of finite Euclidean Ramsey configurations), every nonzero pointed spectrahedral cone with a real-algebraic matrix presentation is linearly isomorphic to the closure of a finite Euclidean Ramsey configuration's positive-definite metric cone. The configuration is centrally symmetric, full-span, and lies on the unit sphere. Its relative-interior and rank correspondence are exact. Strictly feasible rational matrix subspaces admit entirely rational unit-sphere realizations.

This answers the rational spectrahedral open direction in the ProveIt `ramsey_metric_universality` package with the necessary pointedness restriction. Nonpointed cones cannot be linearly isomorphic to closed Ramsey metric cones. The new argument uses matrix frames and controlled Gram perturbations rather than scalar plane blocks.

## Files

* `paper.tex`, `paper.pdf`: full research proof and references (10 pages).
* `verify.py`: exact rational construction and compression; Python 3.10+ with NumPy and SymPy.
* `check_certificate.py`: checks saved coordinates independently of frame generation, reconstructs the rational congruence from paired points, checks exact norm, span and linear constraints, and proves the rank lower bound modulo a prime directly on final normalized coordinates.
* `certificates.json`: two complete rational examples. Include each listed representative and its negative. The 3x3 elliptope cone example is a genuine nonpolyhedral 4-dimensional cone, not a full PSD cone.
* `verification.txt`: actual outputs of both programs.
* `sources.md`: source provenance and limitations.
* `requirements.txt`: Python dependencies.
* `SHA256SUMS`: integrity hashes of the files above.

## Reproduce

```sh
python -m pip install -r requirements.txt
python verify.py --out certificates.json
python check_certificate.py certificates.json
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

A custom input has the form `{"basis": [[[1,0],[0,1]]], "witness": [[1,0],[0,1]]}`. Rational entries may be strings such as `"1/3"`. Run `python verify.py --input input.json --out custom.json`, then `python check_certificate.py custom.json`.

The theoretical construction permits arbitrary rational denominators. The supplied executable uses an elementary four-square search and a finite list of primes for rank compression; large integer inputs may be slow or require an alternate prime. The examples both pass using prime 1000003. Rank modulo a good prime plus the exact annihilation upper bound certifies the rank over the rationals. No floating-point arithmetic is used in the mathematical checks.

## Status

The manuscript contains proofs of the new results, conditional on the imported classification. The code checks the finite realization and linear algebra on examples, not the infinite-coloring classification itself. No Lean formalization or independent specialist review of the new theorem is claimed. The literature check was targeted, not exhaustive. The general proof requires algebraic pencil coefficients; the rational-coordinate guarantee uses a rational strictly feasible section. No claim of optimal dimensions or minimal point count is made. No repository changes were made.
