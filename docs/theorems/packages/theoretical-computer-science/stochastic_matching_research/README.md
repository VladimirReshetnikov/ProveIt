# Exact hardness and high-order rare-event algorithms for stochastic matching

Research packet, December 2, 2026.

The paper proves a polynomial-overhead transfer of the catalogued permanent circuit lower bounds to the expected maximum matching deficiency of an independently thinned complete bipartite graph, and a deterministic high-order approximation hierarchy with explicit error bounds. The circuit lower bounds are conditional on AF-V01/02 as requested; the approximation hierarchy, Taylor theorem, and classical #P-hardness reduction are unconditional. All statements concern the precise models and probability domains described in the paper. Worldwide novelty is not certified.

## Contents

- `paper.tex`, `paper.pdf`: complete 10-page manuscript.
- `reference.py`: exact rational implementation of the local Möbius approximation, independent small-graph exhaustive backend, and permanent-reduction interpolation.
- `verify.py`, `verification.txt`: executed finite regression tests and output.
- `SOURCES.md`: repository blob identifiers, premise and overlap audit.
- `Makefile`: reproduce PDF and tests.
- `SHA256SUMS`: integrity hashes of original packaged files.

## Reproduce

Python 3.10+ (standard library only) and a standard LaTeX installation including AMS, Latin Modern, microtype and hyperref.

```sh
sha256sum -c SHA256SUMS
make pdf
make test
```

The test suite uses exhaustive checks at n=3,4, seeded larger finite graph checks, rational neighborhood enumeration, the sharp rectangle specialization, and two-stage interpolation. The exhaustive reference is not intended for large graphs. The finite tests do not prove the asymptotic bounds, certify AF-V01/02, or constitute a Lean formalization. The approximator itself implements the constructive finite formula of the paper; no large-instance performance benchmark is claimed. The original GitHub repository was not modified.
