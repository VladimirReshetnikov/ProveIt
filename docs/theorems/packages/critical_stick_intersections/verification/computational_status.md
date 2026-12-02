# Computational verification status

The mathematical results are proved in the manuscript. These computations
check finite algebraic interfaces and provide a reproducible illustration;
no finite calculation or simulation substitutes for a proof.

## Recorded checks

| Check | Cases | Outcome |
|---|---:|---|
| Exact Ewens invariant-subset expectation identity | 105 | Passed |
| Permutations independently enumerated for that identity | 5,913 | Orders 1 through 7 |
| Exact paintbox regeneration recursion | 2,555 | Passed |
| Exact finite-alphabet Hausdorff bound | 2,520 | Passed |
| Numerical first-passage roots | 12 | Passed residual check |
| Numerical subcritical exponent optimizations | 9 | Passed comparison check |

The Ewens identity checks use the three rational parameters `1/2`, `1`,
and `3/2`. The paintbox checks cover every positive ordered composition
of total size 1 through 9 at parameters `1/3`, `1/2`, `1`, `3/2`, and `5/2`.
The Hausdorff checks use every four-coordinate probability vector with
denominator four, all unordered pairs of these 35 vectors, and four
alphabets, including nonsymmetric and unnormalized examples. These checks
use exact Python `Fraction` arithmetic. The root and optimization checks
use floating-point SciPy routines and are not interval certificates.

## Seeded experiment

The experiment uses NumPy's default generator with seed **20261201**.
For each of `n = 100, 1000, 10000, 100000, 1000000`, it samples **2,000**
pairs of independent Ewens permutations at the floating-point value of
`theta = 1/(2 log 2)`. It tests whether their invariant-size sets have a
common integer in `[0.1n, 0.9n]`. The observed success counts are,
respectively, **742, 598, 503, 475, 413**.

The cycle-length sampler uses the regenerative beta-binomial law. Random
beta and binomial draws use floating-point routines; attainable sizes
of the sampled integer cycles are then computed exactly by bitsets.
The experiment illustrates finite-size behavior. It does not establish
a lower bound, an optimal exponent for the coincidence probability, or
an asymptotic constant. The chart's error bars are approximate individual
95% binomial intervals; the connecting segments are visual guides.

## Reproducibility

The recorded environment is Python **3.12.14**, NumPy **2.3.5**, SciPy
**1.17.0**, and Matplotlib **3.10.8**. Exact dependency versions and full
commands are in `code/requirements.txt` and `code/README.md`.

Both numerical programs were rerun to separate temporary output files.
Their complete outputs matched `data/algebra_verification.json` and
`data/ewens_verification.json` **byte for byte**. The standalone phase
and experiment figures were generated from the formulas and recorded
data, respectively, and both rendered images were visually inspected.

From the package root:

```bash
python3 code/check_algebra.py
python3 code/verify_ewens.py --trials 2000
python3 code/make_figures.py
```

No proof-assistant build or formal verification is claimed.
