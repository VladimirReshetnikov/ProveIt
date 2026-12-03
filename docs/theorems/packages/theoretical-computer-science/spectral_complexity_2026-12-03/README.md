# Exact spectral statistics on every bounded-degree expander

Research derivation, 3 December 2026.

## Main contribution

For a fixed graph with independently variable positive edge weights, consider A = aI + eta L(c). Assuming the finite-size geometric border-rank bound for square matrix multiplication in the ProveIt web catalog (OpenAI 379.6), exact computation of the heat trace, Gibbs entropy, fixed positive-order quantum Renyi entropy, thermal heat capacity, and trace-normalized SPD entropy on any bounded-degree expander requires Omega(N^(9/8)) bounded-arity C^3 scalar gates, even on any nonempty open subset of a conductance box. The bound remains valid for arbitrarily well-conditioned sparse matrices. The paper proves a more general structural minor-packing theorem for analytic spectral traces and normalized compositions.

For bounded thermal spectral width, the thermal observables admit deterministic N^(1+o(1)) scalar-operation approximation to absolute error N^(-b) for every fixed b > 0, on any bounded-degree graph. A similar approximation result for normalized SPD entropy holds in a shrinking 1/log N neighborhood of the identity. These upper bounds do not use the accepted matrix-multiplication result.

## Files and reproduction

- `paper.tex`: full proof, assumptions and limitations; compile with `latexmk -pdf paper.tex`.
- `paper.pdf`: compiled paper.
- `verify.py`: exact rational and symbolic checks plus numerical spectral-jet and polynomial-approximation checks.
- `verification.txt`: actual recorded successful test output.
- `SOURCES.md`: inspected catalog entries, dependencies, source identifiers, and novelty boundary.
- `requirements.txt`: verification dependencies.
- `build.sh`: run the checks and compile the paper.
- `SHA256SUMS`: integrity hashes of the above deliverables.

```sh
python -m pip install -r requirements.txt
sh build.sh
```

The verification program is a finite sanity check, not formal proof certification. The paper accepts the catalogued upstream border-rank statement as instructed. The lower bound is for bounded-arity smooth scalar computation, not bit complexity, and is not a matching exact upper bound. Neither the upstream statement nor the new derivation has been independently machine-formalized. No changes have been made to the GitHub repository.
