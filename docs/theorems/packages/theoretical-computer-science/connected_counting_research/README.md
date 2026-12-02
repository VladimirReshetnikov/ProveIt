# Subexponential relative counting of connected vertex sets

Research note, 2026-12-01. This is a conditional transfer theorem under the user's instruction to accept the imported source results. The new derivation is the modular projection, small-alphabet witness-polynomial test, sparse-hash second moment, and capped-enumeration combination. It proves relative approximation, not exact integer counting, in arbitrary dense graphs, including inclusion-minimal dominating sets inducing connected subgraphs.

## Files

- `paper.tex`, `paper.pdf`: full mathematical statement and proof, complexity/space accounting, applications, literature discussion and open problems.
- `reference.py`: bounded-width CNF compiler, exact slow DPLL reference backend, small-field fingerprint decision, hash sampler, exact integer parameter schedule, capped enumeration, and full approximate-counting driver. The driver is intentionally not run with the theorem's very large theoretical parameters. Replacing the test backend with the stipulated fast #CNF implementation is necessary for the proved asymptotic runtime.
- `verify.py`, `checks.json`: executable finite exact validation, including graph families, raw extension multiplicities, private-neighbor uniqueness, parity hashes, fingerprints, and cap/threshold bounds.
- `SOURCES.md`: source identification and dependency audit.
- `Makefile`: compile, validate, and clean targets. No third-party Python dependencies.
- `SHA256SUMS`: content checksums.

Run `python3 verify.py` for the exact finite tests. Run `make pdf` with a standard TeX Live installation to compile the paper. The compiler is intended for valid inputs in the paper's class (including the uniqueness condition on visible auxiliaries). `reference.approximate` is a literal demonstration of the algorithm schedule, not a practical implementation. `random.SystemRandom` supplies random bits in the reference; the probability proof assumes ideal independent fair bits.

The source results are accepted as premises; this report does not independently certify them. No Lean proof, priority guarantee, exact integer count of connected sets, or empirical subexponential runtime is asserted. The paper separates manuscript claims from the documented formalization bounds and notes the effect of the weaker formalized space/time variant. No changes were made to any remote repository.
