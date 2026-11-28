# Lean implementation blueprint

This is a concrete integration plan, not a typechecked Lean patch. Names described as “new” below are proposed names. Existing public theorem names and statements should be preserved.

## 1. Baseline and interface

Baseline commit: `9728890ff07679e97537b5c8ff90a9c948f867b7`.

All source paths below are relative to `Analysis/GeneralizedRiemannHypothesis/Lean/grh/src`.

The mathematical contract is

\[
\omega(g)v_P(x)=(\det D)^{-1}G(x)e^{z_+^TBD^{-1}z_-}
\biggl(\sum_{r\le\deg(P)/2}\frac{(-1)^r}{r!}
 (\sum_{i-,j+}(D^{-1}C)_{ij}\partial_i\partial_j)^rP\biggr)
\bigl((A-BD^{-1}C)^Tz_+,D^{-1}z_-\bigr),
\]

where `z = holomorphicCoord ε x = (conj x₊, x₋)`.

Do not introduce an exponential of an unbounded operator. The displayed contraction sum is finite on each polynomial.

## 2. Reuse existing infrastructure

| Existing declaration | Role |
|---|---|
| `New.Fock.integral_gauss` | Accretive complex Gaussian integral with one antiholomorphic source |
| `New.Fock.integral_exp_holomorphicCoord` | Existing translation/source proof pattern at the identity |
| `New.Fock.integrable_exp_mul_realVac` | Gaussian domination of linear exponential growth |
| `New.Fock.beta_mul_realVac` | Exact coherent exponent of a Heisenberg translate of the vacuum |
| `New.Fock.realMultiplier` | `conj (det D)` in split coordinates |
| `New.Fock.polyVector_apply` | Pointwise polynomial-vector formula |
| `valueAt` | Continuous linear point evaluation on the existing model |
| `fockPairing_mul_X` | Move output quadratic monomials onto derivatives of a probe |
| `fockPairing_linSubst` | Match the final adjoint linear substitution |
| `fockPairing_eq_sum` | Finite coefficient/Fischer formula |

Keep the old representation construction, multiplier cocycle and `polyVector` definition. The new theorem is about the existing action. Proving its construction from a formula that already assumes that action would be circular.

## 3. New scalar Gaussian adapter

Proposed declaration: `integral_gauss_linear_sources`.

Input: `H : Matrix ι ι ℂ` with `H.IsAccretive`, and source vectors `a b : ι → ℂ`.

Output:

\[
\int \exp(-y^*Hy+a^Ty+y^*b)\,d\mu(y)
= (\det H)^{-1}\exp(a^TH^{-1}b).
\]

Take `s = H⁻ᴴ *ᵥ star a`, so `star s ᵥ* H = a`. Translate by `s` and use `integral_gauss`. The translated exponent identity is supplied in the report. This should reuse Haar translation invariance, with no contour deformation or new diagonalization theorem.

## 4. Split the signs once

Represent positive and negative coordinates by subtypes, or use the existing `posProj` and block APIs. The report writes them as explicit rectangular blocks only for clarity.

Required algebraic outputs:

1. `Dᴴ * D = 1 + Bᴴ * B`, hence `D` is invertible.
2. With `U = [[1,0],[C,D]]`, `(1 + gᴴ*g)/2 = Uᴴ*U`.
3. `det H = star(det D) * det D`.
4. `U⁻ᴴ *ᵥ b = (w₊, z₋)` for the linear source `b` in the report.
5. `S = A - B*D⁻¹*C = A⁻ᴴ`.
6. For the harmonic corollary, inverse blocks preserve the labels already preserved by `g`.

Factor `(1+gᴴ*g)/2` using this explicit triangular `U`; a general Cholesky decomposition adds unnecessary infrastructure.

## 5. Prefer the scalar finite-moment bridge

Proposed declarations: `realWeil_coherent_apply`, `realWeil_polyVector_normalOrder`.

For fixed `g` and `x`, differentiate the scalar Gaussian integral a finite number of times in its linear-source parameters. Compact parameter sets have the majorant

\[
C(1+\|y\|)^m e^{-c\|y\|^2+C\|y\|},\qquad c>0.
\]

Its integrability permits differentiation under the integral. A monomial of degree `d` needs only `d` derivatives. Extend linearly to `MvPolynomial`. Prove the pointwise formula, then use function extensionality for the existing Fock vectors.

This route does not require a new Banach-valued entire coherent-vector API. Such an API is possible, but should be introduced only if the implementation is demonstrably shorter or has other consumers.

For matrix coefficients, use ordinary polynomials on `ι ⊕ ι` and

```text
expJet N F = sum_{r=0..N} (r! : ℂ)^(-1) • F^r
N = P.totalDegree + Q.totalDegree
```

The source quadratic `F` has zero constant term. The chosen `N` safely captures all derivatives required by the two probes. No `MvPowerSeries` library is needed.

## 6. Derivative: keep existence, replace identification

Retain the current private declarations and their doc blocks:

- `PolynomialVectors.lean` 239–248: `hasDerivAt_det_posProj_add_mul`.
- `PolynomialVectors.lean` 267–302: `differentiableAt_realWeil_polyVector`.

The following is pseudocode, not checked Lean syntax:

```text
have h_exists := differentiableAt_realWeil_polyVector hγ_zero hγ P
let v := deriv (fun t => realWeil (γ t) (polyVector ε P)) 0
have hv : HasDerivAt (...) v 0 := h_exists.hasDerivAt
have hv_eq : v = polyVector ε (weilDeriv ε Y P) := by
  ext x
  have h_eval := hv.map_clm (valueAt x)
  have h_explicit := scalar_derivative_of_normal_order_formula hγ_zero hγ P x
  exact h_eval.unique h_explicit
exact hv.congr_deriv hv_eq
```

This is the same logical pattern as the existing Heisenberg-derivative identification in `Basic.lean`. `γ` need only be differentiable at zero, as in the original theorem. Use smooth finite-dimensional block operations near the identity and the ordinary chain rule; do not silently demand a globally continuously differentiable curve.

The four sign blocks must match `weilDeriv ε Y P = Σ Y_ab raiseOp_a lowerOp_b P`. In particular, the negative-negative block is `-∂_i(X_j P)`, including `-trace(Y₋₋) P`. The positive substitution is `Sᵀz₊`, not `S z₊`.

## 7. Harmonic coefficients: cancel a finite ideal

Preserve the exact source assumptions:

```text
∀ i j, d i = d j → ε i ≠ ε j → pderiv i (pderiv j P) = 0
```

and the same condition for `Q`. Do not substitute a weaker summed-Laplacian notion of joint harmonicity.

The same-label support of `D⁻¹C` kills the input contraction operator. The output quadratic `z₊ᵀBD⁻¹z₋` belongs to the ideal generated by the same-label mixed monomials. Every nonconstant term of its finite exponential jet remains in that ideal. `fockPairing_mul_X` moves such a monomial onto `Q`, where its mixed derivative is zero.

The remaining matrix is

```text
M = diag(S, D⁻ᵀ) = (complexLinearPart g)⁻ᴴ
```

Use `fockPairing_linSubst` and the existing convention `linSubst N Q(z) = Q(Nᵀ z)` to recover exactly `fockMatrixCoeff_eq_fockInner`.

## 8. Boundaries and acceptance checks

The first-port replacement regions are listed in `audit/source_regions.json`: 478 physical lines, 336 comment-stripped code lines and 17 declarations. The retained existence helpers are 46 physical lines and 33 code lines. These are baseline counts; they do not estimate the new bridge's length.

The external public consumers that must continue to elaborate are:

- `Lib/Weil/Fock/OscillatorPair.lean` — derived action and positivity.
- `Lib/SiegelWeil/Reproduction.lean` — harmonic reproduction.
- `New/OneLift/HeckeValues/CharacterLiftNorm.lean` — Fischer normalization.
- The retained monomial pairing theorem in `PolynomialVectors.lean`.

After the public interfaces compile, build the repository's public main theorem module and compare axiom reports with the original baseline. No new assumptions or admitted proofs should enter. Remove helpers only after a compiled dependency check. Measure actual added/removed code and elaboration cost on the same pinned Lean/Mathlib toolchain.

No density, multiplier-cocycle, finite-place, Casimir, theta-congruence or determinant block is credited as a saving here. A longer but structurally clearer kernel abstraction should be described as such if the implemented net line count does not decrease.
