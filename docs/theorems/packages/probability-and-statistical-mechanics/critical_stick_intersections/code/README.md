# Reproducing the computational artifacts

## Building the manuscript PDF

With a complete TeX Live installation, run `pdflatex` on
`critical_stick_intersections.tex` from the package root three times. The
manuscript uses standard LaTeX packages, Latin Modern fonts, and the supplied
PDF figures; no bibliography processor is needed.

For an installation that has TeX sources and fonts but lacks generated
formats or font maps, the supplied script builds those files locally:

```bash
bash code/build_pdf.sh
```

This script uses the installed `pdftex`, `pdflatex`, and `kpsewhich`, creates
a local `.texruntime` directory, and compiles the manuscript three times.
It performs no download, does not change any system TeX configuration, and
disables shell escape. `bash code/build_pdf.sh --setup-only` prepares the
local runtime without compiling the manuscript. The format and map files
can be regenerated and need not be retained with the source archive.

## Running the numerical checks

Run from the package root with Python 3.12 or newer:

```bash
python3 -m pip install -r code/requirements.txt
python3 code/check_algebra.py
python3 code/verify_ewens.py --trials 2000
python3 code/make_figures.py
```

The recorded run used Python 3.12.14, NumPy 2.3.5, SciPy 1.17.0, and
Matplotlib 3.10.8. The seeded experiment uses NumPy's default generator with
seed `20261201`; pinning the recorded versions makes its reproduction most
direct. Each script resolves its outputs relative to its own package root.

## What the files establish

- `check_algebra.py` verifies the paintbox regeneration identity with exact
  rational arithmetic for every positive ordered composition of total size
  one through nine and five rational parameters. It independently forms
  finite alphabet-sum sets and checks their Hausdorff distance against the
  half-l1 bound, including nonsymmetric and unnormalized alphabets. It also
  records floating-point checks of the critical parameters, first-passage
  equation roots, and optimized subcritical exponents. The latter are
  diagnostics, not interval-certified proofs.
- `verify_ewens.py` enumerates all permutations of orders one through seven
  and checks exact invariant-subset expectation formulas at three rational
  Ewens parameters. With `--trials 2000`, it also records an illustrative
  experiment for two critical Ewens permutations.
- `make_figures.py` writes vector PDF figures and 240-dpi PNG versions to
  `figures/`. The phase diagram plots the proved dimension formula. The
  experimental figure reads the recorded data; its connecting segments
  are visual guides and no asymptotic fit is performed.

The JSON results are written to `data/algebra_verification.json` and
`data/ewens_verification.json`. The formal theorems rely on the mathematical
proofs in the manuscript, not on finite computation or simulation.

## Experiment sampling law

In an Ewens(theta) permutation of `r` remaining labels, the cycle containing
the least remaining label has length

`1 + Binomial(r - 1, V)`, where `V ~ Beta(1, theta)`.

Conditional on that cycle's set, the remaining permutation is an independent
Ewens(theta) permutation. This follows either from direct weighted cycle
counting or the beta-binomial mass formula. Recursive sampling therefore
produces the exact cycle-length law; the implementation samples its beta
and binomial primitives in floating-point arithmetic. A binary bitset then
computes all attainable invariant-set cardinalities exactly for the sampled
integer cycle lengths. The experiment uses the floating-point value of
`1/(2 log 2)` and does not replace an exact mathematical proof.
