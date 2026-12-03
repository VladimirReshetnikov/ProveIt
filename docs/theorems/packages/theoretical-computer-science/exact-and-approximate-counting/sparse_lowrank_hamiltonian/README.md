# Subexponential exact Hamiltonian-cycle sums for sparse-plus-low-rank matrices

Research note, 1 December 2026.

The manuscript proves a uniform deterministic bit-complexity transfer from the clique tensor-contraction theorem claimed in Anthropic's ETH project. It computes exact signed rational Hamiltonian-cycle sums of a supplied decomposition A = S + U V^T in time polynomial(L) times 2^O(m/sqrt(log(2+m)) + log binom(n+r,r)), where m is the support size of S, r is the supplied factor width, and L is the input length. It includes dense full-rank zero-one examples. The sparse-only case is prior work; the contribution is the combined structural parameter and global connectivity filter.

## Files

- `main.tex`, `main.pdf`: complete self-contained reduction, explicit upstream premise, proof and bit-complexity audit, comparison with prior work, bibliography, and further questions.
- `verify.py`: Python standard-library exact small-instance audit, including independent reference enumerations and the grouped signed contraction and interpolation identities. It deliberately uses exhaustive backends, not the imported asymptotically fast solver. It is not an implementation of the claimed time bound.
- `verification.txt`: recorded output from the test run (878 exact checks).
- `sources.md`: source provenance and novelty limitations.
- `build.sh`: rebuild PDF and rerun tests.

Run `python3 verify.py` for the finite checks, or `./build.sh` to rebuild everything. The latter needs pdflatex with the standard LaTeX packages used in main.tex. No network access or nonstandard Python packages are needed for these checks.

## Proof status

The mathematical reduction is proved relative to the specific assumed clique algorithm, including its uniform level selection and bounded state/query model. Neither the imported theorem nor the extension was independently machine-checked in this session. No priority assertion is made, and the algorithm is not claimed to find a sparse-plus-low-rank decomposition. A polynomial factor in the input bit length remains; a subexponential bound in n without that factor presumes, for example, polynomial-bit-length instances. The proof is asymptotic and does not establish practical crossover sizes.
