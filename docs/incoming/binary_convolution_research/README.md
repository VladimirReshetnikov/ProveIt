# Binary convolution under arbitrary nuisance

Research note prepared for Vladimir Reshetnikov, 30 November 2026.

## Main deliverable

Read **binary_convolution.pdf**. Its complete editable source is
**binary_convolution.tex**.

Assuming the real-ultraflat existence theorem in the supplied `openai/math`
repository, this note proves that one binary word at each sufficiently large
length gives nearly ideal full convolution for every signal length, every
larger cyclic length, every unitary boundary phase, and arbitrary target and
nuisance sets. Individual variance inflation is quadratic in the flatness
error, independently of the nuisance count.

The exact worst-case bilateral inflation is the reciprocal-spectrum average
`nu = integral n / |p(exp(it))|^2 dt/(2*pi)`. If `F` is binary merit factor,
then `(nu - 1) * F -> 1` along an ultraflat family. The conditional determinant
bound `nu^(-r)` is the exact infimum at every fixed target size `r`, even when
only finite nuisance sets are allowed.

Additional results include all-order asymptotics of binary circulant
determinants, uniform cyclic log-determinant and Gaussian-information formulas,
and explicit Chebyshev bounds for finite-boundary corrections.

## Mathematical status

The repository theorem is accepted as an input, as requested. All deductions
after that input are proved in the manuscript. The underlying Fourier,
Schur-complement, and approximation methods have classical precedents. The
combined quantitative result is developed here, but worldwide novelty and
"breakthrough" status have not been established. No end-to-end Lean or other
proof-assistant verification is claimed.

The final proof uses family 076 of `openai/math`, pinned at commit
`3344da59991ed94f9ba711217b29c1d760badfa6`. The other two named repositories
were surveyed but are not mathematical dependencies of this result.

## Reproduce the exact example

```bash
python3 verify_certificate.py
```

This uses only the Python standard library and exact rational arithmetic.
It certifies the 13-sign word

```text
+ + + + + - - + + - + - +
```

Equivalently, without spaces: `+++++--++-+-+`.

For every frequency, its squared polynomial modulus lies between 9 and 25.
The program proves the lower bound using 112 positive rational Bernstein
coefficients on 16 intervals. It also verifies autocorrelations, merit factor,
the bound `nu <= 43/39`, and exact period-13 Gram/inverse/determinant identities.
The full rational certificate is written to **certificate.json**.

These computations certify this explicit example. They do not prove the
imported asymptotic existence theorem.

## Reproduce the numerical illustration

```bash
python3 -m pip install -r requirements.txt
python3 experiments.py
```

The script uses a fixed random seed. It checks finite Gram and Schur matrices,
cyclic phases, the no-aliasing formulas, and finite-boundary estimates. It
writes **numerical_results.json** and **figures/convolution_example.pdf/png**.
Numerical tests are consistency checks, not mathematical proofs.

## Compile the manuscript

With a complete TeX Live installation:

```bash
latexmk -pdf -interaction=nonstopmode binary_convolution.tex
```

Or with Tectonic:

```bash
tectonic -X compile binary_convolution.tex
```

The checked-in figure is sufficient to compile without running the numerical
experiments. The source uses standard LaTeX packages and no external shell
commands.

## Contents

- `binary_convolution.tex`, `binary_convolution.pdf`: complete mathematical note.
- `verify_certificate.py`, `certificate.json`: exact certificate and its outputs.
- `experiments.py`, `numerical_results.json`: numerical checks and recorded results.
- `figures/`: the standalone scientific illustration.
- `NOVELTY_AND_SCOPE.md`, `sources.json`: provenance and literature distinctions.
- `requirements.txt`: numerical Python dependencies.
- `VALIDATION.txt`: build and verification record.
- `SHA256SUMS`: archive-content integrity hashes.

## Essential scope

Full linear convolution includes every output sample, including the tail.
The matrix statements concern Gram compressions and nuisance Schur complements,
not arbitrary square submatrices or arbitrary output erasures. General boundary
phases give complex wraparound entries. A causal stable inverse is not asserted.

The circulant determinant conclusion is
`log D_circ(n) = (n/2)*log(n) - o(n)`. It does not say that the unrooted ratio
`D_circ(n) / n^(n/2)` tends to one. No numerical convergence rate in `n` is
established.
