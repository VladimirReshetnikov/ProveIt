Reproducibility
===============

From the package root, run:

    python3 code/verify.py
    python3 code/make_figures.py

Dependencies are listed in requirements.txt. The scripts were run with Python 3,
NumPy 2.3.5, SciPy 1.17.0, Matplotlib 3.10.8, and SymPy 1.14.0.

verify.py checks exact rational occupancy/moment/tilted identities, compares the
stable binary numerical evaluator with exact fractions, and checks the
near-uniform crossover derivative symbolically and numerically. It writes
verification/verification_results.json and its text counterpart. These are
computational checks, not a Lean or other formal proof.

make_figures.py writes PDF/PNG figures and their CSV data:

  figures/central_collapse.pdf
  figures/five_regimes.pdf
  figures/near_uniform_crossover.pdf

The binary evaluator sums over t+1 binomial types, rather than enumerating 2^t
donor words. Logarithmic formulas and a small-argument series avoid cancellation
when the contraction coefficient or its complement is tiny. The code retains
finite-n binomial factors. The figures use only derived formulas, not simulated
sample paths. Near-uniform curves use 256-node Gauss-Hermite quadrature.

The reported central-profile errors are observations on the plotted integer
time grids. They are not rigorous error bounds or additional theorem claims.
