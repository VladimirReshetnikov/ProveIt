Verification code for the planar shifted-Laplacian complexity paper.

The algorithms in this directory verify finite algebraic identities and
provide transparent reference calculations. They do not implement the
catalogued fast matrix multiplication algorithm, and finite examples do
not prove an asymptotic lower bound.

Use `python3 verify_all.py` from the archive root to run the complete suite.
Python 3.10+, SymPy, NumPy, and mpmath are sufficient for the checks.
Matplotlib is needed only to regenerate the figure.

Every substantive asymptotic claim is proved in the paper, conditional on
the explicitly stated imported matrix-multiplication theorem.
