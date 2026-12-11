# Quasi-Riemann Hypothesis (Lean 4 Formalization)

Machine-checked Lean `4.32.0` / Mathlib `v4.32.0` formalization of the arithmetic, reciprocity,
Gauss-sum, and 2D Eisenstein-lattice Poisson-summation foundations for *"The Quasi-Riemann
Hypothesis"* (OpenAI, October 5, 2026).

> **Status**: Formalization paused at this checkpoint (10 verified, `sorry`-free modules built into
> `.olean` artifacts). Remaining sections (sextic reciprocity / `G_ray` completion, smooth weight
> separation, Poisson reduction and transfer, quadratic large sieve over `ℤ[ω]`, Kubota–Patterson
> cubic theta function, descent, Hecke $L$-functions, Theorem 1.1, and Corollary 1.2) are not yet
> verified in this commit.

## Verified Modules (Dependency Order)

All 10 modules below build cleanly with zero `sorry`, zero `admit`, and zero custom `axiom`:

1. [`Eisenstein.lean`](Lean/QuasiRiemannHypothesis/Eisenstein.lean) — Eisenstein integer ring
   `𝒪 = ℤ[ω]` (`EisensteinInt`), `EuclideanDomain`, `StrongNormalizationMonoid`, `omega`,
   `lam = 1 + 2ω`, conjugation, norm (`normZ`, `normNat`), `toComplex`, units `units6`, primary
   elements (`IsPrimary`, `existsUnique_unit_mul_isPrimary`, `primaryGen`), `ballFinset` counting,
   `primaryDivisors`, `tauDiv`, `IsSquarefreePrimary`, Möbius function `mu`, `CoprimeToS`, and
   additive character `eAdd`.
2. [`EisensteinArithmetic.lean`](Lean/QuasiRiemannHypothesis/EisensteinArithmetic.lean) —
   `primaryBall`, `primaryPrimesOf`, `radPrimary`, Möbius inversion (`sum_mu_primaryDivisors`),
   and divisor-sum norm bound (`sum_tauDiv_div_norm_le`).
3. [`ResidueSymbols.lean`](Lean/QuasiRiemannHypothesis/ResidueSymbols.lean) — quotient rings
   `QuotMod`, `mkMod`, finite-field structure at primes (`IsGoodPrime`), sextic/cubic/quadratic
   residue symbols (`sexticSym`, `chi`, `cubicSym`, `quadSym`), and `RayClassChar`.
4. [`GaussAndJacobi.lean`](Lean/QuasiRiemannHypothesis/GaussAndJacobi.lean) — prime Gauss and
   Jacobi sums (`gaussSumPrime`, `gammaPrime`, `jacobiSum`), additive/multiplicative character
   orthogonality, Gauss–Jacobi identity, and `chi_four_mul_jacobi`.
5. [`CubicReciprocity.lean`](Lean/QuasiRiemannHypothesis/CubicReciprocity.lean) — unit modulus
   `norm_gammaPrime_eq_one`, cubic Jacobi evaluation `jacobi_cubic_eq_neg_prime`
   ($J(\chi_p^2, \chi_p^2) = -p$), `gammaPrime_two_cube` ($\gamma_2(p)^3 = -\alpha(p)$), and
   `gammaPrime_one_mul_two`.
6. [`ReciprocityLaws.lean`](Lean/QuasiRiemannHypothesis/ReciprocityLaws.lean) — group-algebra
   Frobenius proof (`frobenius_cubic_identity`), supplementary law for `2`
   (`cubicCharInt_two_mod_two`, `sexticSym_four_eq_cubicSym_two`, `chi_four_eq_of_mkMod_neg_two_eq`),
   and full Eisenstein cubic reciprocity (`cubicSym_prime_symm`, `cubicSym_symm`).
7. [`CompositeGaussSums.lean`](Lean/QuasiRiemannHypothesis/CompositeGaussSums.lean) — composite
   Gauss sums (`gaussSum`, `gamma`, `G_arith`, `a_xi`), CRT factorization (`crtEquiv`,
   `gaussSum_mul_of_coprime`, `gamma_mul_of_coprime`), unit modulus `norm_gamma_eq_one`, and
   squarefree primary identities `gamma_two_cube`, `gamma_one_mul_two`, `gamma_one_mul_neg_one`,
   `convert1`, `convert2`, and `a_xi_mul_of_coprime`.
8. [`LatticePoisson.lean`](Lean/QuasiRiemannHypothesis/LatticePoisson.lean) — normalized
   Eisenstein Fourier transform `eisensteinFourier`, shear/scale Jacobian
   `two_div_sqrt3_mul_integral_complex`, 2D lattice Poisson summation `poisson_eisenstein`,
   `PoissonAdmissible`, residue-class Poisson summation `poisson_eisenstein_mod_m`,
   `HasPrimitiveGaussSum`, `poisson_twisted_radial`, and **Lemma 3.2** (`lemma_poisson`).
9. [`QuadraticGaussEval.lean`](Lean/QuasiRiemannHypothesis/QuadraticGaussEval.lean) — quadratic
   Gauss sum `GammaQuad`, closed form `gammaQuadFormula`, `sum_mod_two_eq_gammaQuadFormula`,
   2D real/complex Gaussian Fourier transforms (`eisensteinFourier_realGauss`,
   `eisensteinFourier_gaussQuad`), 1D complex-quadratic Poisson summation
   (`poisson_1d_cexp_quadratic`), and unified 2D complex-quadratic admissibility
   (`poissonAdmissible_of_cexp_quad2D`).
10. [`QuadraticGaussLimit.lean`](Lean/QuasiRiemannHypothesis/QuadraticGaussLimit.lean) —
    Gaussian lattice summability (`summable_exp_neg_normNat`), residue-class mass asymptotics
    (`tendsto_eta_mul_realGauss_mod_m`), admissibility of `gaussQuadFn`
    (`poissonAdmissible_gaussQuad`), and the analytic evaluation `gammaQuad_eq_formula`
    ($\Gamma_{\mathrm{quad}}(c) = \tfrac{1}{2}(1 + i^{-b} + i^a + i^{b-a})$ for $2 \nmid c$).

## Building

From the repository root (`C:\ProveIt`), build strictly serially:

```powershell
$env:LAKE_JOBS = '1'
$env:LEAN_NUM_THREADS = '0'
lake build +QuasiRiemannHypothesis.QuadraticGaussLimit
```
