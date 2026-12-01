# Reproducing the finite checks and figure

Run from the archive's root directory:

```bash
python code/verify_common_noise.py
```

The script requires Python 3.10 or later plus NumPy, SciPy, Matplotlib, and
SymPy. Exact package versions used for the delivered run are recorded in
`artifacts/verification.json`. The random seed is fixed at 20261130.

The script writes:

- `artifacts/verification.json`: every configured check, sample counts,
  numerical tolerances, exact symbolic identities, and the bias counterexample;
- `artifacts/examples.csv`: finite-cube information values underlying the plots;
- `artifacts/common_noise_information.pdf`: vector figure;
- `artifacts/common_noise_information.png`: raster preview of the same figure.

## Scope

The Boolean part enumerates all 12,870 balanced functions on four input bits.
It checks four laws of a common reliability parameter, each with mean 1/2:
constant reliability 1/2, equal probabilities of .15 and .85, uniform reliability
on [0,1], and equal probabilities of 0 and 1. The uniform law uses its exact
Walsh multiplier 1/(k+1), rather than numerical integration.

The randomized part checks 960 balanced soft functions in dimensions 1 through
6; the common-noise contraction; fractional semigroups and the fractional
generator inequality for powers 1/4, 1/2, and 3/4; the equality cases for signed
soft dictators; and 5,000 convexity pairs for the entropy gauge.

These finite floating-point checks are evidence about the implementation and
examples. They do not prove the dimension-independent theorem and do not
replace the mathematical proofs or verify the imported BSC theorem. SymPy
separately checks the displayed derivative identities as exact algebra.

All information values use natural logarithms. The number operator is
normalized by N chi_S = |S| chi_S. No efficient algorithm or numerical
convergence rate is claimed for any external mathematical theorem.

## Quantitative radial stability

The additional refinement has its own independent check; it does not rerun
the larger finite-cube tests or redraw their figure:

```bash
python code/verify_radial_stability.py
```

This script requires NumPy and mpmath. It writes
`artifacts/radial_verification.json` and checks 2,000 weighted and unweighted
finite fields at 90 decimal digits, including small amplitudes, exact boundary
values, constant-magnitude equality cases, and parameters approaching both
ends of the open interval (0,1). Of these fields, 800 are balanced and also
test the reset-channel information deficit. Stable power-series evaluation
near zero avoids cancellation in the entropy function. The numerical sample
does not prove either inequality or establish optimality of the constants
1/256 and 1/512; these constants are justified by the paper's analytic proof.
