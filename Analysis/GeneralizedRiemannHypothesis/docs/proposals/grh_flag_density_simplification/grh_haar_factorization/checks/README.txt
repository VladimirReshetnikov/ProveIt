REPRODUCING THE DIAGNOSTICS

From this directory run:
    python check_haar_factorization.py

Requirements: Python 3, SymPy, NumPy. The recorded run used Python 3.12.14,
SymPy 1.14.0, and NumPy 2.3.5. The script uses no network access and overwrites
results.json and results.txt in its own directory.

The exact calculations use specified Gaussian rational triangular matrices.
They check modular signs, tangent-determinant comparisons, and projected
adjoint formulas in finitely many dimensions. The numerical calculations
use a fixed NumPy seed, positive-diagonal QR, and explicitly reported norms
and tolerances. The rank-2 integral is an exact negative control showing that
the inverse modular character would fail even in the compact case.

These calculations are diagnostics only. They do not prove any general Haar
factorization statement, run Lean, or certify the RH/GRH proof. The separate
hostile-review.txt records mathematical reasoning and remaining obligations.
