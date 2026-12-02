# Reproducing the probability checks and figures

Run from any working directory:

```sh
python3 code/reproduce.py
```

The script resolves its output directory relative to its own location. It
creates `checks/` and `figures/` next to `code/`. Python 3.10 or later plus
NumPy, SciPy, and Matplotlib is sufficient. The versions used for the recorded
run are in `checks/verification_summary.json`.

## Exact computations

`fractions.Fraction` is used throughout these checks:

- Twelve finite-stage density examples for two different four-digit
  geometries verify normalization, support, exact first and second moments,
  the energy recursion, autocorrelation symmetry, and the elementary upper
  bound by the inverse residual length. Both zero-overlap and positive-overlap
  examples are included.
- Eight consecutive finite approximants verify their exact Wasserstein-1
  distance against the residual-length coupling bound.
- All seven nonempty subsets of the example with digit counts 4,4,64 are
  checked at exponents `(1/4,1/4,1/3)`. Comparisons involving a square root are
  certified by squaring positive quantities and comparing exact rationals.
- Two piecewise-linear autocorrelations are checked to have integral exactly
  `1/2` on the positive half-line.

Outputs: `exact_density_checks.json`, `exact_boundary_checks.json`, and the
exact autocorrelation-mass entries in `overlap_diagnostics.json`.

## Numerical diagnostics

These outputs use floating-point arithmetic and are explicitly labeled as
diagnostics:

- Conditional overlap integrals in two finite-stage examples, with numerical
  quadrature error estimates. These estimates are not certified enclosures.
- A fixed-seed comparison of the subset and ordered-prefix criteria in 1,800
  random parameter vectors of dimensions 1 through 8. Parameters too close to
  floating-point boundaries are excluded. The mathematical equivalence is
  proved in the paper; random checking does not prove it.
- Scalar roots defining the critical exponent, a table of all seven subset
  thresholds for the worked example, and the one-parameter phase transition.

The two figures are delivered as vector PDFs and 200-dpi PNGs. Plot labels
describe mathematical formulas, not measurements or Monte Carlo estimates.

## Limits

The program does not construct the infinite random densities, prove their
almost-sure regularity, verify every real parameter, estimate tail constants,
or provide a proof-assistant formalization. Those claims, where established,
belong to the written argument. No Monte Carlo simulation is used.
