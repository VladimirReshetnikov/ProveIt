# Numerical evidence and reproduction

Run `python3 checks/verify_allocation.py` from the package root. The script needs
Python 3, NumPy, SciPy, and Matplotlib. It writes `numerical_results.json` and
regenerates all three PDF/PNG figures in `../figures/`.

The experiment is the limiting Gaussian model, with `c=1` and lower-tail
exponents `nu=0.5, 1, 2`. It does not simulate finite-disorder trees.

## What is checked

- The Gaussian error integral is evaluated stably with 160-point Gauss-Hermite
  quadrature and compared with 240-point quadrature. Its value at zero,
  monotonicity on a finite grid, and analytic union bounds are checked.
- Each pointwise lower envelope is computed by scanning derivative sign
  changes, refining all detected local minima, and comparing candidates.
  Independent samples compare 33- and 129-point scans, with different
  quadrature orders. The method does not assume convexity of the error profile.
- The finite-grid identity `h(s)=t_s+s*e(t_s)` and its integrated version are
  checked. The latter also monitors interpolation error.
- The Mellin constant for `nu=0.5` is integrated both by Simpson's rule and
  by adaptive quadrature of the interpolant.
- The resulting cost/error curves are checked for the expected monotonicity.
  Fixed-budget error tails are compared with their Mellin constants.
- In the critical window `nu=1+eta/L`, the multiplier is solved for the target
  error `exp(-L)` at `L=10,25,50` and 41 values of `eta` from -4 to 4. Target
  residuals are recorded, and the resulting costs are compared with the
  explicit crossover function.

The JSON records versions, parameters, errors, thresholds, constants, and
the plotted data. These are numerical consistency checks. They are not
interval-arithmetic certificates, proofs of the infinite limits, or checks of
the imported reconstruction theorems. The manuscript supplies the proofs.

## Integration ranges

The envelope grid uses `log(s)` from -50 to 66. Environment integration uses
`log(y)` from `-log(lambda)-50` to 3, so it follows the small-information
boundary layer when the Lagrange multiplier is large. Fixed-budget Mellin
integration uses `log(t)` from -50 to `log(400)`. These ranges give visually
stable curves in the displayed regime; the numerical checks do not turn the
omitted tails into a formal certified enclosure.

## Figures

`allocation_scaling.pdf` compares the three optimized cost regimes and their
sharp leading constants. Convergence in the critical logarithmic-squared case
is slow; the visible discrepancy is expected, not a fitted change of constant.

`fixed_budget_and_policy.pdf` shows the power-law fixed-budget tail and the
universal pointwise allocation profile `t_s/s`. The latter tends to zero for
both extremely small and extremely large scaled information: exceptionally
difficult environments receive little effort under an average-error target,
while easy environments require little effort.

`critical_crossover.pdf` compares the changing-exponent family with
`(6/sqrt(pi))*(eta-1+exp(-eta))/eta^2`, using its continuous value at zero.
It concerns the limiting Gamma family only, not a simultaneous finite-tree
weak-disorder limit. The figure shows `eta` from -2 to 2 for legibility;
the JSON retains all 41 sampled values from -4 to 4.
