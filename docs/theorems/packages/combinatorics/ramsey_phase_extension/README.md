# Generic Euclidean Ramsey thresholds in every dimension

Research note dated December 2, 2026. The proof is conditional on the imported OpenAI family 172 tensor-field classification (as requested) and uses the prior ProveIt corank-one theorem for the already settled high-parameter branch. The newly proved regime is uniform in dimension, not a finite numerical extrapolation.

## Contents

- `paper.tex`, `paper.pdf`: complete manuscript, including proofs, citations, exact scope, and further research questions (10 pages).
- `verify.py`: exact finite-field checks of the cycle/commutator construction for d=4,...,24 and of six concrete chart instances in dimensions 7, 8, 9.
- `verification.txt`: recorded successful run.
- `sample_witnesses.npz`: original integer chart locations and chart velocity arrays from the successful run. Keys are `a_d_k_c`, `B_d_k_c`.
- `thresholds.csv`: illustrative predicted thresholds in the proved range for dimensions 7 through 100, including the known high-parameter branch at k=G+1.
- `proof_audit.md`: proof dependencies and limitations.
- `Makefile`, `requirements.txt`, `SHA256SUMS`: reproducibility aids.

## Rebuild

Run `make pdf` with a standard TeX Live installation; `make check` with Python 3 and NumPy installed replays the exact checks with the fixed seed. The provided witness arrays record the original integer inputs; the script deterministically regenerates them using NumPy's PCG64 generator. The finite computations corroborate the proof and are not needed for the uniform theorem.

The paper is an ordinary written proof, not a Lean verification, and historical priority is provisional. No repository modifications were made.
