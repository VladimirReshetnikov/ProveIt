# Verification record

This directory separates exact finite-instance algebra, floating-point diagnostics, and the mathematical proof in `../paper.pdf`. The computations are designed to catch index, transpose, permutation, cyclicity, and factorial errors. They do not prove the universal estimates or verify the accepted constant-two numerical-range theorem.

The two included result files report `all_checks_passed: true`:

- **[verification.json](verification.json)** — the primary exact and numerical checks.
- **[extensions.json](extensions.json)** — the supplemental exact algebra checks.

**[proof_review.md](proof_review.md)** records the analytic issues examined in
two separate AI reviews. **[latex_build.json](latex_build.json)** records the
successful PDF compilation, with no final LaTeX warnings. The final PDF was
also rendered and visually inspected for layout and formula clipping.

## Exact checks in the primary program

The `exact_checks` array in `verification.json` contains **15 named checks**. These use exact SymPy rational complex arithmetic.

| Recorded check name | Orders | Count | What is compared |
| --- | --- | ---: | --- |
| `ordered_kernel_equals_alternating_tensor` | 1, 2, 3, 4, 5 | 5 | An independently assembled ordered polynomial chain and its alternating-transpose tensor contraction, including rectangular factors. |
| `mixed_frechet_coefficient_equals_permutation_sum` | 1, 2, 3, 4 | 4 | Squarefree multivariate coefficient extraction and the sum of ordered kernels over all permutations of the directions. |
| `trace_derivative_equals_derivative_of_fprime` | 2, 4, 6 | 3 | An even directional trace derivative and the cyclic formula involving the derivative of `f'`. |
| `trace_taylor_integral_remainder` | 2, 4, 6 | 3 | Direct polynomial trace remainders and symbolic integrals with their Taylor factorials. |

The tensor checks use ordinary transpose in odd slots, rather than adjoint. Nonreal entries make that distinction observable in the tests. The tested node dimensions are stored explicitly in the JSON file.

### Separately recorded exact lower-bound obstruction

The `lower_obstruction` object is an additional exact check, separate from the 15 entries above. It uses

\[
A=\begin{pmatrix}0&2\\0&0\end{pmatrix},\qquad
E=\begin{pmatrix}1/2&0\\1/\sqrt2&1/2\end{pmatrix},\qquad
f(z)=z^3/6.
\]

The program verifies `||E||HS^2 = 1` and

\[
\operatorname{Tr}D^2f(A)[E,E]=\sqrt2,
\qquad
\operatorname{Tr}\mathcal R_2(f;A,\varepsilon E)
=\frac{\varepsilon^2}{\sqrt2}+\frac{\varepsilon^3}{24}.
\]

Using the exact numerical-radius formula in the paper, the normalized remainder ratio tends to `1/sqrt(2)`. At `epsilon = 1/4` its exact value is

\[
-\frac{13}{322}+\frac{863\sqrt2}{1932}
=0.5913386668364291\ldots>\frac12.
\]

This verifies the algebra of the example that rules out a universal second-order coefficient `1/2` for arbitrary nonnormal endpoints. The argument establishing the numerical-radius formula and the implication for a universal constant is given in the paper.

## Exact checks in the supplemental program

The `checks` array in `extensions.json` contains **10 named checks**, also using exact SymPy arithmetic.

| Recorded check name | Orders or degrees | Count | What is checked |
| --- | --- | ---: | --- |
| `endpoint_spectral_support_obstruction` | Second-order remainder for `f(z) = z^3` | 1 | Both endpoint spectra are `{0}`, but the trace remainder equals `-3` while `f''(0) = 0`. |
| `measure_mass_polynomial` | 2, 4, 6 | 3 | The highest coefficient in `(A+tE)^k/k!` is `E^k/k!`, giving the required total measure mass after taking the trace. |
| `log_relative_determinant_coefficient` | 1 through 6 | 6 | Coefficients of the formal scalar logarithm of `det(I-tT)` equal `-Tr(T^j)/j`. |

The determinant tests check the local algebraic identity. The existence, uniqueness, and global exterior bound for the logarithm are proved analytically in the paper.

## Seeded numerical diagnostics

The random seed is **20261201**. All matrix tests use the explicitly nonnormal matrix

\[
A=\begin{pmatrix}0&2\\0&0\end{pmatrix},
\]

whose numerical range is exactly the closed unit disk. Directions are complex Gaussian matrices normalized in Hilbert-Schmidt norm. Tests cover orders 1 through 6, with Hilbert-Schmidt output at odd orders and operator-norm output at even orders.

| Diagnostic | Cases per order | Orders | Total |
| --- | ---: | --- | ---: |
| Mixed Fréchet derivative norm bound | 12 | 1 through 6 | 72 |
| Taylor remainder norm bound | 8 | 1 through 6 | 48 |
| **Matrix cases** | | | **120** |
| Additional even directional trace-derivative comparisons | 12 | 2, 4, 6 | 36 |
| Additional even trace-remainder comparisons | 8 | 2, 4, 6 | 24 |
| **Scalar trace comparisons** | | | **60** |

For the derivative tests, scalar derivative suprema are bounded analytically on the unit disk. For the remainder tests, the perturbation has Hilbert-Schmidt norm `1/8`, so the endpoint numerical-range hull is enclosed by the disk of radius `1.125`. The program uses the polynomial coefficient triangle bound on that disk. It does not estimate these suprema by sampling boundary points.

The matrix calculations and norm evaluations use floating-point arithmetic, without interval enclosure. The JSON records the largest ratio of the computed left-hand side to the asserted upper bound in each group. All recorded ratios are below one. These are numerical diagnostics, not certified universal inequalities.

The trace comparisons are reported separately from the 120 matrix cases: the derivative trace tests use a repeated direction, and the remainder trace tests evaluate the trace of the corresponding computed remainder. They should not be described as 180 independent matrix examples.

## Reproduction

From the package's top-level directory:

```bash
python3 -m pip install -r requirements.txt
python3 code/verify_perturbation.py --output verification/verification.json
python3 code/verify_extensions.py
```

The recorded primary run used Python **3.12.14**, SymPy **1.14.0**, and NumPy **2.3.5**. Its elapsed time was approximately **47.3 seconds** in the creation environment; runtime elsewhere will vary. Exact identities should not depend on the random seed or floating-point libraries. Minor changes in numerical ratios can arise across library versions and platforms.

The figure is reproducible independently:

```bash
python3 code/make_figure.py
```

It uses explicit disk and ellipse formulas. Its parameters are recorded in `../figures/geometry.json`. The figure is an illustration of geometric localization, not a numerical proof of a theorem.

To rebuild the manuscript after installing a suitable LaTeX toolchain:

```bash
python3 code/build_pdf.py
```

These files make no claim of Lean or other proof-assistant verification, independent human review, exhaustive literature coverage, or worldwide priority. The written proofs and the limited novelty comparison appear in the paper.
