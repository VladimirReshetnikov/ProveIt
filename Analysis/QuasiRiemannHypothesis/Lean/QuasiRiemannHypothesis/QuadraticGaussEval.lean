import QuasiRiemannHypothesis.LatticePoisson

/-!
# Analytic Evaluation of the Eisenstein Quadratic Gauss Sum

This module proves equation \eqref{eq:quadratic-gaussian} of `paper2.tex` (Appendix A.1):
for every `c ∈ 𝒪` with `¬ 2 ∣ c`,
$$\Gamma_{\mathrm{quad}}(c) := |c|^{-1} \sum_{x \bmod c} e(x^2 / c)
  = \frac{1}{2} \sum_{y \bmod 2\mathcal{O}} e(-c y^2 / 4)
  = \frac{1 + i^{-b} + i^a + i^{b - a}}{2} \qquad (c = a + b\omega).$$

Proof outline:
1. Evaluate the Eisenstein Fourier transform of the pure real Gaussian `g_η(z) = exp(-π η ‖z‖²)`
   via `integral_cexp_quadratic`, obtaining `eisensteinFourier g_η w = (2 / (√3 η)) exp(-4π ‖w‖² / (3 η))`.
2. Deduce by `poisson_eisenstein_mod_m` that for any `m ≠ 0` and `a ∈ 𝒪`,
   `η * ∑' l : 𝒪, exp(-π η ‖a + m l‖²) → 2 / (√3 N(m))` as `η ↓ 0`.
3. Evaluate `eisensteinFourier f_η w` for `f_η(z) = e(z²/c) exp(-π η ‖z‖²)` using the single
   rotation `u = exp(i (arg c / 2 + π / 4))` to decouple `f_η(z) e(-z w)` into two 1D complex
   Gaussians evaluated by `integral_cexp_quadratic`.
4. Apply `poisson_eisenstein` to `f_η`, multiply by `η`, and take `η ↓ 0`.
-/

noncomputable section

open Complex Real Finset MeasureTheory Filter Topology
open scoped Classical FourierTransform

namespace QuasiRiemannHypothesis
namespace EisensteinInt

/-! ### 1. Definitions -/

/-- Normalized quadratic Gauss sum `Γ_quad(c) = |c|⁻¹ ∑_{x mod c} e(x² / c)`. -/
def GammaQuad (c : EisensteinInt) : ℂ :=
  if hc : c ≠ 0 then
    letI : Fintype (QuotMod c) := @Fintype.ofFinite _ (finite_quotMod hc)
    (Real.sqrt (normNat c) : ℂ)⁻¹ * ∑ x : QuotMod c, eMod c (x ^ 2)
  else 0

/-- Explicit closed-form evaluation of `Γ_quad(a + bω)` (`paper2.tex`, line 2817):
`(1 + i^{-b} + i^a + i^{b - a}) / 2`. -/
def gammaQuadFormula (c : EisensteinInt) : ℂ :=
  (1 / 2 : ℂ) * (1 + Complex.I ^ (-c.b) + Complex.I ^ c.a + Complex.I ^ (c.b - c.a))

/-- The four representatives `{0, 1, ω, 1 + ω}` of `𝒪 / 2𝒪` give `gammaQuadFormula c`. -/
lemma sum_mod_two_eq_gammaQuadFormula (c : EisensteinInt) :
    (1 / 2 : ℂ) * (eAdd (-(toComplex c * (toComplex 0) ^ 2 / 4)) +
      eAdd (-(toComplex c * (toComplex 1) ^ 2 / 4)) +
      eAdd (-(toComplex c * (toComplex omega) ^ 2 / 4)) +
      eAdd (-(toComplex c * (toComplex (1 + omega)) ^ 2 / 4))) =
      gammaQuadFormula c := by
  unfold gammaQuadFormula
  congr 1
  -- Compute eAdd (-(toComplex c * y² / 4)) for y ∈ {0, 1, ω, 1 + ω}:
  have h0 : eAdd (-(toComplex c * (toComplex 0) ^ 2 / 4)) = 1 := by
    simp [eAdd_zero]
  have h1 : eAdd (-(toComplex c * (toComplex 1) ^ 2 / 4)) = Complex.I ^ (-c.b) := by
    unfold eAdd
    have him : (-(toComplex c * (toComplex 1) ^ 2 / 4)).im = -(c.b : ℝ) * Real.sqrt 3 / 8 := by
      simp [toComplex, omegaC]; ring
    rw [him]
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have harg : 4 * (Real.pi : ℂ) * Complex.I * ↑(-(c.b : ℝ) * Real.sqrt 3 / 8) / (Real.sqrt 3 : ℂ) =
        (-c.b : ℤ) * ((Real.pi / 2 : ℂ) * Complex.I) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr h3]; ring
    rw [harg, Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]
  have h2 : eAdd (-(toComplex c * (toComplex omega) ^ 2 / 4)) = Complex.I ^ c.a := by
    unfold eAdd
    have hsq : toComplex omega ^ 2 = toComplex (omega ^ 2) := (map_pow toComplex omega 2).symm
    have hmul : toComplex c * toComplex omega ^ 2 = toComplex (c * omega ^ 2) := by
      rw [hsq, ← map_mul]
    rw [hmul]
    have him : (-(toComplex (c * omega ^ 2) / 4)).im = (c.a : ℝ) * Real.sqrt 3 / 8 := by
      have hb : (c * omega ^ 2).b = -c.a := by simp [omega, sq]
      simp [toComplex, omegaC, hb]; ring
    rw [him]
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have harg : 4 * (Real.pi : ℂ) * Complex.I * ↑((c.a : ℝ) * Real.sqrt 3 / 8) / (Real.sqrt 3 : ℂ) =
        (c.a : ℤ) * ((Real.pi / 2 : ℂ) * Complex.I) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr h3]; ring
    rw [harg, Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]
  have h3_term : eAdd (-(toComplex c * (toComplex (1 + omega)) ^ 2 / 4)) = Complex.I ^ (c.b - c.a) := by
    unfold eAdd
    have hsq : toComplex (1 + omega) ^ 2 = toComplex ((1 + omega) ^ 2) :=
      (map_pow toComplex (1 + omega) 2).symm
    have hmul : toComplex c * toComplex (1 + omega) ^ 2 = toComplex (c * (1 + omega) ^ 2) := by
      rw [hsq, ← map_mul]
    rw [hmul]
    have him : (-(toComplex (c * (1 + omega) ^ 2) / 4)).im = ((c.b - c.a : ℤ) : ℝ) * Real.sqrt 3 / 8 := by
      have hb : (c * (1 + omega) ^ 2).b = c.a - c.b := by simp [omega, sq]
      simp [toComplex, omegaC, hb]; ring
    rw [him]
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have harg : 4 * (Real.pi : ℂ) * Complex.I * ↑(((c.b - c.a : ℤ) : ℝ) * Real.sqrt 3 / 8) / (Real.sqrt 3 : ℂ) =
        ((c.b - c.a : ℤ) : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr h3]; ring
    rw [harg, Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]
  rw [h0, h1, h2, h3_term]

/-! ### 2. Pure 2D real Gaussian Fourier transform and lattice mass asymptotics -/

/-- Pure 2D real Gaussian `g_η(z) = exp(-π η ‖z‖²)`. -/
def realGauss (η : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-((Real.pi * η * ‖z‖ ^ 2 : ℝ) : ℂ))

/-- Fourier transform of the pure 2D real Gaussian:
`eisensteinFourier (realGauss η) w = (2 / (√3 η)) * exp(-4π ‖w‖² / (3 η))` for `η > 0`. -/
lemma eisensteinFourier_realGauss {η : ℝ} (hη : 0 < η) (w : ℂ) :
    eisensteinFourier (realGauss η) w =
      ((2 / (Real.sqrt 3 * η) : ℝ) : ℂ) *
        Complex.exp (-((4 * Real.pi * ‖w‖ ^ 2 / (3 * η) : ℝ) : ℂ)) := by
  unfold eisensteinFourier realGauss
  have hmeas : MeasurePreserving Complex.measurableEquivRealProd volume volume :=
    Complex.volume_preserving_equiv_real_prod
  have hint1 : ∫ z : ℂ, Complex.exp (-((Real.pi * η * ‖z‖ ^ 2 : ℝ) : ℂ)) * eAdd (-(z * w)) =
      ∫ p : ℝ × ℝ,
        Complex.exp (-((Real.pi * η : ℝ) : ℂ) * (p.1 : ℂ) ^ 2 +
          (-((4 * Real.pi / Real.sqrt 3 * w.im : ℝ) : ℂ) * Complex.I) * (p.1 : ℂ) + 0) *
        Complex.exp (-((Real.pi * η : ℝ) : ℂ) * (p.2 : ℂ) ^ 2 +
          (-((4 * Real.pi / Real.sqrt 3 * w.re : ℝ) : ℂ) * Complex.I) * (p.2 : ℂ) + 0) := by
    have hcomp := (hmeas.integral_comp' (g := fun p : ℝ × ℝ =>
      Complex.exp (-((Real.pi * η * ‖Complex.measurableEquivRealProd.symm p‖ ^ 2 : ℝ) : ℂ)) *
        eAdd (-(Complex.measurableEquivRealProd.symm p * w)))).symm
    simp only [MeasurableEquiv.symm_apply_apply] at hcomp
    rw [← hcomp]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun ⟨x, y⟩ => ?_)
    dsimp only [eAdd]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hnsq : ‖Complex.measurableEquivRealProd.symm (x, y)‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    have him : (-(Complex.measurableEquivRealProd.symm (x, y) * w)).im =
        -(x * w.im + y * w.re) := by
      simp [Complex.mul_im]
    rw [hnsq, him]
    push_cast
    ring
  rw [hint1, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul
      (f := fun x : ℝ => Complex.exp (-((Real.pi * η : ℝ) : ℂ) * (x : ℂ) ^ 2 +
        (-((4 * Real.pi / Real.sqrt 3 * w.im : ℝ) : ℂ) * Complex.I) * (x : ℂ) + 0))
      (g := fun y : ℝ => Complex.exp (-((Real.pi * η : ℝ) : ℂ) * (y : ℂ) ^ 2 +
        (-((4 * Real.pi / Real.sqrt 3 * w.re : ℝ) : ℂ) * Complex.I) * (y : ℂ) + 0))]
  have hb_re : (-((Real.pi * η : ℝ) : ℂ)).re < 0 := by
    simp only [Complex.neg_re, Complex.ofReal_re, neg_lt_zero]; positivity
  rw [integral_cexp_quadratic hb_re, integral_cexp_quadratic hb_re]
  simp only [neg_neg, mul_neg, div_neg, zero_sub]
  have hpi_div : (Real.pi : ℂ) / ((Real.pi * η : ℝ) : ℂ) = ((η⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hη.ne']
  rw [hpi_div]
  have hcpow_mul : (((η⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ)) * (((η⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
      ((η⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hη.ne'))]
    norm_num
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hnsq_w : (w.im : ℂ) ^ 2 + (w.re : ℂ) ^ 2 = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    push_cast; ring
  calc ((2 / Real.sqrt 3 : ℝ) : ℂ) *
        ((((η⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
          Complex.exp ((-((4 * Real.pi / Real.sqrt 3 * w.im : ℝ) : ℂ) * Complex.I) ^ 2 /
            (4 * ((Real.pi * η : ℝ) : ℂ)))) *
        (((η⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
          Complex.exp ((-((4 * Real.pi / Real.sqrt 3 * w.re : ℝ) : ℂ) * Complex.I) ^ 2 /
            (4 * ((Real.pi * η : ℝ) : ℂ)))))
      = ((2 / Real.sqrt 3 : ℝ) : ℂ) *
          ((((η⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((η⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
          Complex.exp (((-((4 * Real.pi / Real.sqrt 3 * w.im : ℝ) : ℂ) * Complex.I) ^ 2 +
            (-((4 * Real.pi / Real.sqrt 3 * w.re : ℝ) : ℂ) * Complex.I) ^ 2) /
            (4 * ((Real.pi * η : ℝ) : ℂ)))) := by
        rw [add_div, Complex.exp_add]; ring
    _ = ((2 / (Real.sqrt 3 * η) : ℝ) : ℂ) *
          Complex.exp (-((4 * Real.pi * ‖w‖ ^ 2 / (3 * η) : ℝ) : ℂ)) := by
        rw [hcpow_mul, ← mul_assoc]
        congr 1
        · rw [← Complex.ofReal_mul]; congr 1; field_simp [hη.ne']
        · congr 1
          have h3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
          have hnum : (-((4 * Real.pi / Real.sqrt 3 * w.im : ℝ) : ℂ) * Complex.I) ^ 2 +
              (-((4 * Real.pi / Real.sqrt 3 * w.re : ℝ) : ℂ) * Complex.I) ^ 2 =
              -(16 * (Real.pi : ℂ) ^ 2 / 3) * ((‖w‖ ^ 2 : ℝ) : ℂ) := by
            rw [← hnsq_w]
            push_cast
            have hI : Complex.I ^ 2 = -1 := Complex.I_sq
            field_simp [h3]
            rw [hsq3, hI]
            ring
          rw [hnum]
          push_cast
          field_simp [hpi, hηC]
          ring

/-! ### 3. Complex 2D Gaussian Fourier transform (`paper2.tex` line 2798) -/

/-- The damped quadratic phase `f_η(z) = e(z²/c) * exp(-π η ‖z‖²)`. -/
def gaussQuadFn (c : EisensteinInt) (η : ℝ) (z : ℂ) : ℂ :=
  eAdd (z ^ 2 / toComplex c) * realGauss η z

/-- The damping parameter `r_η = 1 + 3 N(c) η² / 16` (`paper2.tex` line 2799). -/
def rEta (c : EisensteinInt) (η : ℝ) : ℝ :=
  1 + 3 * (normNat c : ℝ) * η ^ 2 / 16

lemma rEta_pos (c : EisensteinInt) (η : ℝ) : 0 < rEta c η := by
  unfold rEta; positivity

/-- **2D complex Gaussian Fourier transform** (`paper2.tex`, line 2798):
for `c ≠ 0` and `η > 0`,
`eisensteinFourier (gaussQuadFn c η) w = (|c| / (2 √r_η)) * exp(-π η N(c) ‖w‖² / (4 r_η)) * e(-c w² / (4 r_η))`. -/
theorem eisensteinFourier_gaussQuad {c : EisensteinInt} (hc : c ≠ 0) {η : ℝ} (hη : 0 < η)
    (w : ℂ) :
    eisensteinFourier (gaussQuadFn c η) w =
      ((‖toComplex c‖ / (2 * Real.sqrt (rEta c η)) : ℝ) : ℂ) *
        Complex.exp (-((Real.pi * η * (normNat c : ℝ) * ‖w‖ ^ 2 / (4 * rEta c η) : ℝ) : ℂ)) *
        eAdd (-(toComplex c * w ^ 2 / ((4 * rEta c η : ℝ) : ℂ))) := by
  unfold eisensteinFourier gaussQuadFn realGauss
  have hcC : toComplex c ≠ 0 := fun h => hc (toComplex_injective (by simpa using h))
  have hc_pos : 0 < ‖toComplex c‖ := norm_pos_iff.mpr hcC
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  -- Single rotation u = exp(I * (arg c / 2 + π / 4)) with ‖u‖ = 1 and u² = (c / ‖c‖) * I.
  let u : ℂ := Complex.exp (Complex.I * ((Complex.arg (toComplex c) / 2 + Real.pi / 4 : ℝ) : ℂ))
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, mul_comm Complex.I]
    exact Complex.norm_exp_ofReal_mul_I _
  have hu_sq : u ^ 2 = (toComplex c / (‖toComplex c‖ : ℂ)) * Complex.I := by
    rw [sq, ← Complex.exp_add]
    have harg : Complex.I * ↑(Complex.arg (toComplex c) / 2 + Real.pi / 4) +
        Complex.I * ↑(Complex.arg (toComplex c) / 2 + Real.pi / 4) =
        (Complex.arg (toComplex c) : ℂ) * Complex.I + (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    have hpolar := Complex.norm_mul_exp_arg_mul_I (toComplex c)
    congr 1
    rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hc_pos.ne'), mul_comm]
    exact hpolar
  -- Rotate the integral by u using integral_comp_mul_unit!
  rw [← integral_comp_mul_unit
    (fun z => eAdd (z ^ 2 / toComplex c) * Complex.exp (-((Real.pi * η * ‖z‖ ^ 2 : ℝ) : ℂ)) *
      eAdd (-(z * w))) hu_norm]
  -- Define the two complex Gaussian coefficients b_+ and b_- (conjugates of each other).
  let α : ℝ := 4 * Real.pi / (Real.sqrt 3 * ‖toComplex c‖)
  let bp : ℂ := ((Real.pi * η : ℝ) : ℂ) - (α : ℂ) * Complex.I
  let bm : ℂ := ((Real.pi * η : ℝ) : ℂ) + (α : ℂ) * Complex.I
  have hbp_re : 0 < bp.re := by
    simp only [bp, sub_re, ofReal_re, mul_re, I_re, I_im, mul_zero, ofReal_im, mul_one, sub_zero]
    positivity
  have hbm_re : 0 < bm.re := by
    simp only [bm, add_re, ofReal_re, mul_re, I_re, I_im, mul_zero, ofReal_im, mul_one, sub_zero, add_zero]
    positivity
  -- Change to (s, t) ∈ ℝ × ℝ via Complex.volume_preserving_equiv_real_prod.
  have hmeas : MeasurePreserving Complex.measurableEquivRealProd volume volume :=
    Complex.volume_preserving_equiv_real_prod
  have hint_prod : ∫ z : ℂ,
        eAdd ((u * z) ^ 2 / toComplex c) * Complex.exp (-((Real.pi * η * ‖u * z‖ ^ 2 : ℝ) : ℂ)) *
          eAdd (-(u * z * w)) =
      ∫ p : ℝ × ℝ,
        Complex.exp (-bp * (p.1 : ℂ) ^ 2 +
          (-((4 * Real.pi / Real.sqrt 3 * (u * w).im : ℝ) : ℂ) * Complex.I) * (p.1 : ℂ) + 0) *
        Complex.exp (-bm * (p.2 : ℂ) ^ 2 +
          (-((4 * Real.pi / Real.sqrt 3 * (u * w).re : ℝ) : ℂ) * Complex.I) * (p.2 : ℂ) + 0) := by
    have hcomp := (hmeas.integral_comp' (g := fun p : ℝ × ℝ =>
      let z := Complex.measurableEquivRealProd.symm p
      eAdd ((u * z) ^ 2 / toComplex c) * Complex.exp (-((Real.pi * η * ‖u * z‖ ^ 2 : ℝ) : ℂ)) *
        eAdd (-(u * z * w)))).symm
    simp only [MeasurableEquiv.symm_apply_apply] at hcomp
    rw [← hcomp]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun ⟨s, t⟩ => ?_)
    dsimp only [eAdd]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    set z : ℂ := Complex.measurableEquivRealProd.symm (s, t)
    have hnorm_uz : ‖u * z‖ ^ 2 = s ^ 2 + t ^ 2 := by
      rw [norm_mul, hu_norm, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [z, sq]
    have him_sq : ((u * z) ^ 2 / toComplex c).im = (s ^ 2 - t ^ 2) / ‖toComplex c‖ := by
      have h1 : (u * z) ^ 2 / toComplex c = (z ^ 2 * Complex.I) / (‖toComplex c‖ : ℂ) := by
        rw [mul_pow, hu_sq]
        field_simp [hcC, Complex.ofReal_ne_zero.mpr hc_pos.ne']
      rw [h1, Complex.div_ofReal_im]
      simp [z, sq, Complex.mul_im, Complex.mul_re]
    have him_lin : (-(u * z * w)).im = -(s * (u * w).im + t * (u * w).re) := by
      have h1 : -(u * z * w) = -(z * (u * w)) := by ring
      rw [h1]
      simp [z, Complex.mul_im]
    rw [hnorm_uz, him_sq, him_lin]
    simp only [bp, bm, α]
    push_cast
    ring
  rw [hint_prod, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul
      (f := fun s : ℝ => Complex.exp (-bp * (s : ℂ) ^ 2 +
        (-((4 * Real.pi / Real.sqrt 3 * (u * w).im : ℝ) : ℂ) * Complex.I) * (s : ℂ) + 0))
      (g := fun t : ℝ => Complex.exp (-bm * (t : ℂ) ^ 2 +
        (-((4 * Real.pi / Real.sqrt 3 * (u * w).re : ℝ) : ℂ) * Complex.I) * (t : ℂ) + 0)),
    integral_cexp_quadratic (show (-bp).re < 0 by simp [hbp_re]),
    integral_cexp_quadratic (show (-bm).re < 0 by simp [hbm_re])]
  simp only [neg_neg, mul_neg, div_neg, zero_sub]
  -- Evaluate the prefactor: (2/√3) * (π/bp)^(1/2) * (π/bm)^(1/2) = ‖c‖ / (2 √r_η).
  have hbm_conj : bm = starRingEnd ℂ bp := by
    apply Complex.ext <;> simp [bp, bm]
  have hcpow_prod : ((Real.pi : ℂ) / bp) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) / bm) ^ (1 / 2 : ℂ) =
      ((Real.pi / ‖bp‖ : ℝ) : ℂ) := by
    have hconj_div : (Real.pi : ℂ) / bm = starRingEnd ℂ ((Real.pi : ℂ) / bp) := by
      rw [map_div₀, Complex.conj_ofReal, hbm_conj]
    have hre_pos : 0 < ((Real.pi : ℂ) / bp).re := by
      rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
      exact div_pos (mul_pos Real.pi_pos hbp_re) (Complex.normSq_pos.mpr (by
        intro h0; rw [h0] at hbp_re; simp at hbp_re))
    have harg_ne : ((Real.pi : ℂ) / bp).arg ≠ Real.pi := by
      intro h; have := Complex.arg_eq_pi_iff.mp h; linarith
    have hconj_cpow : (starRingEnd ℂ ((Real.pi : ℂ) / bp)) ^ (1 / 2 : ℂ) =
        starRingEnd ℂ (((Real.pi : ℂ) / bp) ^ (1 / 2 : ℂ)) := by
      have h := congrArg (starRingEnd ℂ) (Complex.cpow_conj ((Real.pi : ℂ) / bp) (1 / 2 : ℂ) harg_ne)
      simpa only [starRingEnd_self_apply, map_div₀, map_one, map_ofNat] using h.symm
    have hsq_cpow : (((Real.pi : ℂ) / bp) ^ (1 / 2 : ℂ)) ^ 2 = (Real.pi : ℂ) / bp := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_mul]
      · norm_num
      · have him : (Complex.log ((Real.pi : ℂ) / bp) * (1 / 2 : ℂ)).im =
            ((Real.pi : ℂ) / bp).arg / 2 := by
          rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.log_im]; ring
        rw [him]
        have h1 := Complex.neg_pi_lt_arg ((Real.pi : ℂ) / bp)
        linarith [Real.pi_pos]
      · have him : (Complex.log ((Real.pi : ℂ) / bp) * (1 / 2 : ℂ)).im =
            ((Real.pi : ℂ) / bp).arg / 2 := by
          rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.log_im]; ring
        rw [him]
        have h2 := Complex.arg_le_pi ((Real.pi : ℂ) / bp)
        linarith [Real.pi_pos]
    rw [hconj_div, hconj_cpow, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← norm_pow,
      hsq_cpow, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hnorm_bp : ‖bp‖ = 4 * Real.pi / (Real.sqrt 3 * ‖toComplex c‖) * Real.sqrt (rEta c η) := by
    have hnsq_c : ‖toComplex c‖ ^ 2 = (normNat c : ℝ) := by
      rw [← Complex.normSq_eq_norm_sq, normSq_toComplex]
    have hsq : ‖bp‖ ^ 2 = (4 * Real.pi / (Real.sqrt 3 * ‖toComplex c‖) * Real.sqrt (rEta c η)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : bp.re = Real.pi * η := by simp [bp]
      have him : bp.im = -α := by simp [bp]
      rw [hre, him, mul_pow, Real.sq_sqrt (rEta_pos c η).le]
      unfold rEta
      simp only [α]
      rw [← hnsq_c]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      field_simp [hsqrt3_pos.ne', hc_pos.ne']
      rw [hsq3]
      ring
    have h1 : 0 ≤ ‖bp‖ := norm_nonneg _
    have h2 : 0 ≤ 4 * Real.pi / (Real.sqrt 3 * ‖toComplex c‖) * Real.sqrt (rEta c η) := by positivity
    nlinarith [sq_abs ‖bp‖]
  have hpref : ((2 / Real.sqrt 3 : ℝ) : ℂ) *
      (((Real.pi : ℂ) / bp) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) / bm) ^ (1 / 2 : ℂ)) =
      ((‖toComplex c‖ / (2 * Real.sqrt (rEta c η)) : ℝ) : ℂ) := by
    rw [hcpow_prod, hnorm_bp, ← Complex.ofReal_mul]
    congr 1
    have hr_pos : 0 < Real.sqrt (rEta c η) := Real.sqrt_pos.mpr (rEta_pos c η)
    field_simp [hsqrt3_pos.ne', Real.pi_ne_zero, hc_pos.ne', hr_pos.ne']
    ring
  -- Combine the two Gaussian exponents!
  have hbp_bm : bp * bm = ((‖bp‖ ^ 2 : ℝ) : ℂ) := by
    rw [hbm_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hbp_ne : bp ≠ 0 := by intro h0; rw [h0] at hbp_re; simp at hbp_re
  have hbm_ne : bm ≠ 0 := by intro h0; rw [h0] at hbm_re; simp at hbm_re
  have hexp_sum :
      (-((4 * Real.pi / Real.sqrt 3 * (u * w).im : ℝ) : ℂ) * Complex.I) ^ 2 / (4 * bp) +
      (-((4 * Real.pi / Real.sqrt 3 * (u * w).re : ℝ) : ℂ) * Complex.I) ^ 2 / (4 * bm) =
      -((Real.pi * η * (normNat c : ℝ) * ‖w‖ ^ 2 / (4 * rEta c η) : ℝ) : ℂ) +
      4 * (Real.pi : ℂ) * Complex.I *
        (((-(toComplex c * w ^ 2 / ((4 * rEta c η : ℝ) : ℂ))).im : ℝ) : ℂ) / (Real.sqrt 3 : ℂ) := by
    -- Key identities for u * w:
    have hsum_sq : (u * w).im ^ 2 + (u * w).re ^ 2 = ‖w‖ ^ 2 := by
      have : ‖u * w‖ ^ 2 = ‖w‖ ^ 2 := by rw [norm_mul, hu_norm, one_mul]
      rw [← this, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hdiff_sq : (u * w).im ^ 2 - (u * w).re ^ 2 = (toComplex c * w ^ 2).im / ‖toComplex c‖ := by
      have hre : ((u * w) ^ 2).re = (u * w).re ^ 2 - (u * w).im ^ 2 := by
        rw [sq, Complex.mul_re]; ring
      have h2 : (u * w) ^ 2 = ((toComplex c * w ^ 2) / (‖toComplex c‖ : ℂ)) * Complex.I := by
        rw [mul_pow, hu_sq]; ring
      have h3 : ((u * w) ^ 2).re = -((toComplex c * w ^ 2).im / ‖toComplex c‖) := by
        rw [h2, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_sub, mul_one,
          Complex.div_ofReal_im]
      linarith
    have him_rhs : (-(toComplex c * w ^ 2 / ((4 * rEta c η : ℝ) : ℂ))).im =
        -(toComplex c * w ^ 2).im / (4 * rEta c η) := by
      rw [Complex.neg_im, Complex.div_ofReal_im]
      ring
    rw [him_rhs]
    have hnsq_c : ‖toComplex c‖ ^ 2 = (normNat c : ℝ) := by
      rw [← Complex.normSq_eq_norm_sq, normSq_toComplex]
    have hcomb : (-((4 * Real.pi / Real.sqrt 3 * (u * w).im : ℝ) : ℂ) * Complex.I) ^ 2 / (4 * bp) +
        (-((4 * Real.pi / Real.sqrt 3 * (u * w).re : ℝ) : ℂ) * Complex.I) ^ 2 / (4 * bm) =
        -((16 * (Real.pi : ℂ) ^ 2 / 3) *
          (((Real.pi * η : ℝ) : ℂ) * (((u * w).im ^ 2 + (u * w).re ^ 2 : ℝ) : ℂ) +
            (α : ℂ) * Complex.I * (((u * w).im ^ 2 - (u * w).re ^ 2 : ℝ) : ℂ))) /
          (4 * ((‖bp‖ ^ 2 : ℝ) : ℂ)) := by
      rw [← hbp_bm]
      have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have h3C : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt3_pos.ne'
      have hstep : (-((4 * Real.pi / Real.sqrt 3 * (u * w).im : ℝ) : ℂ) * Complex.I) ^ 2 / (4 * bp) +
          (-((4 * Real.pi / Real.sqrt 3 * (u * w).re : ℝ) : ℂ) * Complex.I) ^ 2 / (4 * bm) =
          ((-((4 * Real.pi / Real.sqrt 3 * (u * w).im : ℝ) : ℂ) * Complex.I) ^ 2 * bm +
           (-((4 * Real.pi / Real.sqrt 3 * (u * w).re : ℝ) : ℂ) * Complex.I) ^ 2 * bp) / (4 * (bp * bm)) := by
        field_simp [hbp_ne, hbm_ne]
      rw [hstep]
      congr 1
      simp only [bp, bm]
      push_cast
      simp only [mul_pow, div_pow, neg_sq]
      field_simp [h3C]
      rw [hsq3, Complex.I_sq]
      ring
    rw [hcomb, hsum_sq, hdiff_sq, hnorm_bp]
    have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h3C : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt3_pos.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hc_normC : (‖toComplex c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hrC : (rEta c η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rEta_pos c η).ne'
    have hsq_r : (Real.sqrt (rEta c η) : ℂ) ^ 2 = (rEta c η : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (rEta_pos c η).le]
    simp only [α]
    rw [← hnsq_c]
    push_cast
    simp only [mul_pow, div_pow]
    rw [hsq3, hsq_r]
    field_simp [h3C, hpiC, hc_normC, hrC]
    ring
  calc ((2 / Real.sqrt 3 : ℝ) : ℂ) *
        ((((Real.pi : ℂ) / bp) ^ (1 / 2 : ℂ) *
          Complex.exp ((-((4 * Real.pi / Real.sqrt 3 * (u * w).im : ℝ) : ℂ) * Complex.I) ^ 2 / (4 * bp))) *
        (((Real.pi : ℂ) / bm) ^ (1 / 2 : ℂ) *
          Complex.exp ((-((4 * Real.pi / Real.sqrt 3 * (u * w).re : ℝ) : ℂ) * Complex.I) ^ 2 / (4 * bm))))
      = (((2 / Real.sqrt 3 : ℝ) : ℂ) *
          (((Real.pi : ℂ) / bp) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) / bm) ^ (1 / 2 : ℂ))) *
        Complex.exp ((-((4 * Real.pi / Real.sqrt 3 * (u * w).im : ℝ) : ℂ) * Complex.I) ^ 2 / (4 * bp) +
          (-((4 * Real.pi / Real.sqrt 3 * (u * w).re : ℝ) : ℂ) * Complex.I) ^ 2 / (4 * bm)) := by
        rw [Complex.exp_add]; ring
    _ = ((‖toComplex c‖ / (2 * Real.sqrt (rEta c η)) : ℝ) : ℂ) *
        Complex.exp (-((Real.pi * η * (normNat c : ℝ) * ‖w‖ ^ 2 / (4 * rEta c η) : ℝ) : ℂ)) *
        eAdd (-(toComplex c * w ^ 2 / ((4 * rEta c η : ℝ) : ℂ))) := by
        rw [hpref, hexp_sum, Complex.exp_add, ← mul_assoc]; rfl

/-! ### 4. 1D and 2D Complex Gaussian Poisson Admissibility -/

/-- 1D Fourier transform of a complex Gaussian `x ↦ cexp (-A x² + B x + C)` with `A.re > 0`. -/
lemma fourier_cexp_quadratic {A B C : ℂ} (hA : 0 < A.re) (t : ℝ) :
    𝓕 (fun x : ℝ => Complex.exp (-A * (x : ℂ) ^ 2 + B * (x : ℂ) + C)) t =
      ((Real.pi : ℂ) / A) ^ (1 / 2 : ℂ) *
        Complex.exp ((B - 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ 2 / (4 * A) + C) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hrew : (fun x : ℝ =>
      Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) •
        Complex.exp (-A * (x : ℂ) ^ 2 + B * (x : ℂ) + C)) =
      fun x : ℝ =>
        Complex.exp (-A * (x : ℂ) ^ 2 + (B - 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) * (x : ℂ) + C) := by
    ext x
    rw [smul_eq_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hrew, integral_cexp_quadratic (show (-A).re < 0 by simp [hA])]
  simp only [neg_neg, mul_neg, div_neg, sub_neg_eq_add]
  ring_nf

/-- Elementary `O(|x|⁻²)` decay of `x ↦ cexp (-A x² + B x + C)` with `A.re > 0`. -/
lemma isBigO_cexp_quadratic_rpow {A B C : ℂ} (hA : 0 < A.re) :
    (fun x : ℝ => Complex.exp (-A * (x : ℂ) ^ 2 + B * (x : ℂ) + C)) =O[cocompact ℝ]
      fun x : ℝ => |x| ^ (-2 : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.exp C.re * (2 / A.re), ?_⟩
  rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
  have hbound : ∀ x : ℝ, max 1 (2 * |B.re| / A.re) < |x| →
      ‖Complex.exp (-A * (x : ℂ) ^ 2 + B * (x : ℂ) + C)‖ ≤
        Real.exp C.re * (2 / A.re) * ‖|x| ^ (-2 : ℝ)‖ := by
    intro x hx
    have hx1 : 1 < |x| := lt_of_le_of_lt (le_max_left _ _) hx
    have hxB : 2 * |B.re| / A.re < |x| := lt_of_le_of_lt (le_max_right _ _) hx
    have hnorm : ‖Complex.exp (-A * (x : ℂ) ^ 2 + B * (x : ℂ) + C)‖ =
        Real.exp (-A.re * x ^ 2 + B.re * x + C.re) := by
      rw [Complex.norm_exp]
      congr 1
      simp only [← Complex.ofReal_pow, add_re, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    rw [hnorm]
    have hBx : B.re * x ≤ (A.re / 2) * x ^ 2 := by
      have h1 : B.re * x ≤ |B.re| * |x| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 : |B.re| ≤ (A.re / 2) * |x| := by
        have := (div_lt_iff₀ hA).mp hxB
        linarith
      calc B.re * x ≤ |B.re| * |x| := h1
        _ ≤ ((A.re / 2) * |x|) * |x| := mul_le_mul_of_nonneg_right h2 (abs_nonneg x)
        _ = (A.re / 2) * x ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    have hexp_le : Real.exp (-A.re * x ^ 2 + B.re * x + C.re) ≤
        Real.exp C.re * Real.exp (-((A.re / 2) * x ^ 2)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hu_pos : 0 < (A.re / 2) * x ^ 2 := by
      have hx_pos : 0 < x ^ 2 := by nlinarith [sq_abs x]
      positivity
    have hinv_exp : Real.exp (-((A.re / 2) * x ^ 2)) ≤ ((A.re / 2) * x ^ 2)⁻¹ := by
      rw [Real.exp_neg]
      have h1 : (A.re / 2) * x ^ 2 ≤ Real.exp ((A.re / 2) * x ^ 2) := by
        linarith [Real.add_one_le_exp ((A.re / 2) * x ^ 2)]
      exact inv_anti₀ hu_pos h1
    have hrpow : ‖|x| ^ (-2 : ℝ)‖ = (x ^ 2)⁻¹ := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
        show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
        show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, sq_abs]
    rw [hrpow]
    calc Real.exp (-A.re * x ^ 2 + B.re * x + C.re)
        ≤ Real.exp C.re * Real.exp (-((A.re / 2) * x ^ 2)) := hexp_le
      _ ≤ Real.exp C.re * ((A.re / 2) * x ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_exp (Real.exp_pos _).le
      _ = Real.exp C.re * (2 / A.re) * (x ^ 2)⁻¹ := by
          rw [mul_inv, inv_div]; ring
  set R := max 1 (2 * |B.re| / A.re) + 1
  constructor
  · rw [Filter.eventually_atBot]
    refine ⟨-R, fun x hx => hbound x ?_⟩
    have hneg : x < 0 := by linarith [le_max_left 1 (2 * |B.re| / A.re)]
    rw [abs_of_neg hneg]; linarith
  · rw [Filter.eventually_atTop]
    refine ⟨R, fun x hx => hbound x ?_⟩
    have hpos : 0 < x := by linarith [le_max_left 1 (2 * |B.re| / A.re)]
    rw [abs_of_pos hpos]; linarith

/-- 1D Poisson summation for any complex Gaussian `x ↦ cexp (-A x² + B x + C)` with `A.re > 0`. -/
lemma poisson_1d_cexp_quadratic {A B C : ℂ} (hA : 0 < A.re) :
    ∑' n : ℤ, Complex.exp (-A * (n : ℂ) ^ 2 + B * (n : ℂ) + C) =
      ∑' m : ℤ, 𝓕 (fun x : ℝ => Complex.exp (-A * (x : ℂ) ^ 2 + B * (x : ℂ) + C)) (m : ℝ) := by
  have hcont : Continuous (fun x : ℝ => Complex.exp (-A * (x : ℂ) ^ 2 + B * (x : ℂ) + C)) := by
    refine Complex.continuous_exp.comp ?_
    exact ((continuous_const.mul ((Complex.continuous_ofReal).pow 2)).add
      (continuous_const.mul Complex.continuous_ofReal)).add continuous_const
  have hFf_eq : (𝓕 (fun x : ℝ => Complex.exp (-A * (x : ℂ) ^ 2 + B * (x : ℂ) + C))) =
      fun t : ℝ => ((Real.pi : ℂ) / A) ^ (1 / 2 : ℂ) *
        Complex.exp (-((Real.pi : ℂ) ^ 2 / A) * (t : ℂ) ^ 2 +
          (-(Real.pi : ℂ) * Complex.I * B / A) * (t : ℂ) + (B ^ 2 / (4 * A) + C)) := by
    ext t
    rw [fourier_cexp_quadratic hA t]
    congr 2
    have hAne : A ≠ 0 := by intro h0; rw [h0] at hA; simp at hA
    field_simp [hAne]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hA'_re : 0 < ((Real.pi : ℂ) ^ 2 / A).re := by
    rw [Complex.div_re]
    have hpi2 : ((Real.pi : ℂ) ^ 2).re = Real.pi ^ 2 ∧ ((Real.pi : ℂ) ^ 2).im = 0 := by
      rw [← Complex.ofReal_pow]; exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
    rw [hpi2.1, hpi2.2, zero_mul, zero_div, add_zero]
    exact div_pos (mul_pos (sq_pos_of_pos Real.pi_pos) hA) (Complex.normSq_pos.mpr (by
      intro h0; rw [h0] at hA; simp at hA))
  have hFf_bigO : (𝓕 (fun x : ℝ => Complex.exp (-A * (x : ℂ) ^ 2 + B * (x : ℂ) + C))) =O[cocompact ℝ]
      fun x : ℝ => |x| ^ (-2 : ℝ) := by
    rw [hFf_eq]
    exact (isBigO_cexp_quadratic_rpow hA'_re).const_mul_left _
  have h := Real.tsum_eq_tsum_fourier_of_rpow_decay hcont (b := 2) (by norm_num)
    (isBigO_cexp_quadratic_rpow hA) hFf_bigO 0
  simpa using h

/-- Summability of `p : ℤ × ℤ ↦ Real.exp (-δ * (p.1² + p.2²))` for `δ > 0`. -/
lemma summable_exp_neg_sq_int_prod {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun p : ℤ × ℤ => Real.exp (-δ * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) := by
  have h1 : Summable (fun n : ℤ => Real.exp (-δ * (n : ℝ) ^ 2)) := by
    have hbigO : (fun x : ℝ => Real.exp (-δ * x ^ 2)) =O[cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
      have h := isBigO_cexp_quadratic_rpow (A := (δ : ℂ)) (B := 0) (C := 0) (by simpa using hδ)
      refine h.norm_left.congr' (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun _ => rfl)
      simp only [zero_mul, add_zero, Complex.norm_exp, neg_re, mul_re, ofReal_re, ofReal_im,
        mul_zero, sub_zero, ← Complex.ofReal_pow]
    exact summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
      (hbigO.comp_tendsto Int.tendsto_coe_cofinite)
  have hprod : Summable (fun p : ℤ × ℤ => Real.exp (-δ * (p.1 : ℝ) ^ 2) * Real.exp (-δ * (p.2 : ℝ) ^ 2)) :=
    h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine hprod.congr fun p => ?_
  rw [← Real.exp_add]; congr 1; ring

/-- Key 5-line Schur-complement positive-definiteness identity for 2D complex Gaussians:
if `∀ x₁ x₂ : ℝ, (A x₁² + 2 B x₁ x₂ + D x₂²).re ≥ δ (x₁² + x₂²)` with `δ > 0`, then for all `m₁ x₂ : ℝ`,
setting `q = B x₂ + π I m₁` and `z₀ = -q / A`, we have
`(D x₂² - q² / A).re ≥ δ * (‖z₀‖² + x₂²)`. -/
lemma schur_re_ge {A B D : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hpd : ∀ x₁ x₂ : ℝ, δ * (x₁ ^ 2 + x₂ ^ 2) ≤ (A * (x₁ : ℂ) ^ 2 + 2 * B * (x₁ : ℂ) * (x₂ : ℂ) + D * (x₂ : ℂ) ^ 2).re)
    (m₁ x₂ : ℝ) :
    let q : ℂ := B * (x₂ : ℂ) + (Real.pi : ℂ) * Complex.I * (m₁ : ℂ)
    δ * (‖-q / A‖ ^ 2 + x₂ ^ 2) ≤ (D * (x₂ : ℂ) ^ 2 - q ^ 2 / A).re := by
  intro q
  have hA_re : δ ≤ A.re := by
    have := hpd 1 0; simpa using this
  have hAne : A ≠ 0 := by intro h0; rw [h0] at hA_re; simp at hA_re; linarith
  set z₀ : ℂ := -q / A
  have hAz : A * z₀ + q = 0 := by simp only [z₀]; field_simp [hAne]; ring
  have hre_zero : (starRingEnd ℂ z₀ * (A * z₀ + q)).re = 0 := by rw [hAz, mul_zero, zero_re]
  have hsum_eq : (D * (x₂ : ℂ) ^ 2 - q ^ 2 / A).re =
      (D * (x₂ : ℂ) ^ 2 + z₀ * q + starRingEnd ℂ z₀ * (A * z₀ + q)).re := by
    rw [add_re, hre_zero, add_zero]
    congr 1
    simp only [z₀]; field_simp [hAne]; ring
  have hrew : (D * (x₂ : ℂ) ^ 2 + z₀ * q + starRingEnd ℂ z₀ * (A * z₀ + q)).re =
      (A * (z₀.re : ℂ) ^ 2 + 2 * B * (z₀.re : ℂ) * (x₂ : ℂ) + D * (x₂ : ℂ) ^ 2).re +
        A.re * z₀.im ^ 2 := by
    have hzz : starRingEnd ℂ z₀ * z₀ = ((z₀.re ^ 2 + z₀.im ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_apply]; push_cast; ring
    have hz_add : z₀ + starRingEnd ℂ z₀ = ((2 * z₀.re : ℝ) : ℂ) := by
      rw [Complex.add_conj]
    have halg : D * (x₂ : ℂ) ^ 2 + z₀ * q + starRingEnd ℂ z₀ * (A * z₀ + q) =
        A * (starRingEnd ℂ z₀ * z₀) + (z₀ + starRingEnd ℂ z₀) * q + D * (x₂ : ℂ) ^ 2 := by ring
    rw [halg, hzz, hz_add]
    simp only [q, ← Complex.ofReal_pow, add_re, mul_re, ofReal_re, ofReal_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
    ring
  rw [hsum_eq, hrew]
  have h1 := hpd z₀.re x₂
  have hnsq : ‖z₀‖ ^ 2 = z₀.re ^ 2 + z₀.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hnsq]
  nlinarith [sq_nonneg z₀.im]

/-- Unified 2D complex Gaussian admissibility: if `f : ℂ → ℂ` satisfies
`f (basisMap (x₁, x₂)) = cexp (-(A x₁² + 2 B x₁ x₂ + D x₂²) + E x₁ + F x₂ + G)` with
`(A x₁² + 2 B x₁ x₂ + D x₂²).re ≥ δ (x₁² + x₂²)` (`δ > 0`), then `PoissonAdmissible f`. -/
theorem poissonAdmissible_of_cexp_quad2D {f : ℂ → ℂ} {A B D E F G : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hf_eq : ∀ x₁ x₂ : ℝ, f (basisMap (x₁, x₂)) =
      Complex.exp (-(A * (x₁ : ℂ) ^ 2 + 2 * B * (x₁ : ℂ) * (x₂ : ℂ) + D * (x₂ : ℂ) ^ 2) +
        E * (x₁ : ℂ) + F * (x₂ : ℂ) + G))
    (hpd : ∀ x₁ x₂ : ℝ, δ * (x₁ ^ 2 + x₂ ^ 2) ≤
      (A * (x₁ : ℂ) ^ 2 + 2 * B * (x₁ : ℂ) * (x₂ : ℂ) + D * (x₂ : ℂ) ^ 2).re)
    (h_dual : Summable (fun h : EisensteinInt => eisensteinFourier f (toComplex h))) :
    PoissonAdmissible f := by
  have hA_re : 0 < A.re := by have := hpd 1 0; simp at this; linarith
  have hAne : A ≠ 0 := by intro h0; rw [h0] at hA_re; simp at hA_re
  -- Schur complement D' = D - B² / A has Re(D') ≥ δ > 0:
  have hD'_re : 0 < (D - B ^ 2 / A).re := by
    have h := schur_re_ge hδ hpd 0 1
    simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_one, one_pow, mul_one] at h
    nlinarith [sq_nonneg ‖-B / A‖]
  -- Explicit formula for the 1D partial Fourier transform in x₁:
  have hF1 : ∀ (x₂ m₁ : ℝ),
      𝓕 (fun x₁ : ℝ => f (basisMap (x₁, x₂))) m₁ =
        ((Real.pi : ℂ) / A) ^ (1 / 2 : ℂ) *
          Complex.exp (-(D - B ^ 2 / A) * (x₂ : ℂ) ^ 2 +
            (F - B * (E - 2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ)) / A) * (x₂ : ℂ) +
            ((E - 2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ)) ^ 2 / (4 * A) + G)) := by
    intro x₂ m₁
    have hslice : (fun x₁ : ℝ => f (basisMap (x₁, x₂))) =
        fun x₁ : ℝ => Complex.exp (-A * (x₁ : ℂ) ^ 2 +
          (E - 2 * B * (x₂ : ℂ)) * (x₁ : ℂ) + (-D * (x₂ : ℂ) ^ 2 + F * (x₂ : ℂ) + G)) := by
      ext x₁; rw [hf_eq x₁ x₂]; congr 1; ring
    rw [hslice, fourier_cexp_quadratic hA_re m₁]
    congr 2
    field_simp [hAne]
    ring
  -- Helper: Gaussian bound on ‖f (basisMap (x₁, x₂))‖:
  have hbound_orig : ∃ M > 0, ∀ x₁ x₂ : ℝ,
      ‖f (basisMap (x₁, x₂))‖ ≤ M * Real.exp (-(δ / 2) * (x₁ ^ 2 + x₂ ^ 2)) := by
    refine ⟨Real.exp (G.re + (E.re ^ 2 + F.re ^ 2) / (2 * δ)), Real.exp_pos _, fun x₁ x₂ => ?_⟩
    rw [hf_eq x₁ x₂, Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 := hpd x₁ x₂
    have hre : (-(A * (x₁ : ℂ) ^ 2 + 2 * B * (x₁ : ℂ) * (x₂ : ℂ) + D * (x₂ : ℂ) ^ 2) +
        E * (x₁ : ℂ) + F * (x₂ : ℂ) + G).re =
        -(A * (x₁ : ℂ) ^ 2 + 2 * B * (x₁ : ℂ) * (x₂ : ℂ) + D * (x₂ : ℂ) ^ 2).re +
        E.re * x₁ + F.re * x₂ + G.re := by
      simp only [add_re, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    rw [hre]
    have hE : E.re * x₁ ≤ (δ / 2) * x₁ ^ 2 + E.re ^ 2 / (2 * δ) := by
      have : 0 ≤ (δ * x₁ - E.re) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (δ * x₁ - E.re) ^ 2 / (2 * δ) := div_nonneg this (by positivity)
      have h3 : (δ * x₁ - E.re) ^ 2 / (2 * δ) = (δ / 2) * x₁ ^ 2 - E.re * x₁ + E.re ^ 2 / (2 * δ) := by
        field_simp [hδ.ne']; ring
      linarith
    have hF : F.re * x₂ ≤ (δ / 2) * x₂ ^ 2 + F.re ^ 2 / (2 * δ) := by
      have : 0 ≤ (δ * x₂ - F.re) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (δ * x₂ - F.re) ^ 2 / (2 * δ) := div_nonneg this (by positivity)
      have h3 : (δ * x₂ - F.re) ^ 2 / (2 * δ) = (δ / 2) * x₂ ^ 2 - F.re * x₂ + F.re ^ 2 / (2 * δ) := by
        field_simp [hδ.ne']; ring
      linarith
    have hadd_div : (E.re ^ 2 + F.re ^ 2) / (2 * δ) = E.re ^ 2 / (2 * δ) + F.re ^ 2 / (2 * δ) :=
      add_div _ _ _
    linarith
  -- Prove Integrable f volume first so we can reuse it in step 6.
  have hf_int : Integrable f volume := by
    obtain ⟨M, hM, hb⟩ := hbound_orig
    have hcont_f : Continuous f := by
      have hrepr : ∀ z : ℂ, basisMap (z.re + z.im / Real.sqrt 3, 2 * z.im / Real.sqrt 3) = z := by
        intro z
        apply Complex.ext
        · simp [basisMap_apply, omegaC]; ring
        · simp [basisMap_apply, omegaC]
          have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [h3]
      have hcomp : f = fun z : ℂ =>
          f (basisMap (z.re + z.im / Real.sqrt 3, 2 * z.im / Real.sqrt 3)) := by
        ext z; rw [hrepr]
      rw [hcomp]
      simp_rw [hf_eq]
      refine Complex.continuous_exp.comp ?_
      have hc1 : Continuous (fun z : ℂ => ((z.re + z.im / Real.sqrt 3 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (Complex.continuous_re.add (Complex.continuous_im.div_const _))
      have hc2 : Continuous (fun z : ℂ => ((2 * z.im / Real.sqrt 3 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_const.mul Complex.continuous_im).div_const _)
      exact (((((continuous_const.mul (hc1.pow 2)).add
        ((continuous_const.mul hc1).mul hc2)).add (continuous_const.mul (hc2.pow 2))).neg.add
        (continuous_const.mul hc1)).add (continuous_const.mul hc2)).add continuous_const
    have hnorm_bound : ∀ z : ℂ,
        ‖f z‖ ≤ M * Real.exp (-(δ / 4) * (z.re ^ 2 + z.im ^ 2)) := by
      intro z
      set x₁ := z.re + z.im / Real.sqrt 3
      set x₂ := 2 * z.im / Real.sqrt 3
      have hrepr : basisMap (x₁, x₂) = z := by
        apply Complex.ext
        · simp [x₁, x₂, basisMap_apply, omegaC]; ring
        · simp [x₁, x₂, basisMap_apply, omegaC]
          have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [h3]
      rw [← hrepr]
      refine (hb x₁ x₂).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM.le
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hge : (z.re ^ 2 + z.im ^ 2) / 2 ≤ x₁ ^ 2 + x₂ ^ 2 := by
        have hdiff : x₁ ^ 2 + x₂ ^ 2 - (z.re ^ 2 + z.im ^ 2) / 2 =
            (z.re / Real.sqrt 2 + z.im * Real.sqrt 2 / Real.sqrt 3) ^ 2 +
            (z.im ^ 2) / 2 := by
          simp only [x₁, x₂]
          have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [h3ne, h2ne]
          ring_nf
          rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hsq3, hsq2]
          ring
        nlinarith [sq_nonneg (z.re / Real.sqrt 2 + z.im * Real.sqrt 2 / Real.sqrt 3), sq_nonneg z.im]
      rw [hrepr]
      nlinarith
    have hmeas : MeasurePreserving Complex.measurableEquivRealProd volume volume :=
      Complex.volume_preserving_equiv_real_prod
    have hg_int : Integrable (fun z : ℂ => M * Real.exp (-(δ / 4) * (z.re ^ 2 + z.im ^ 2))) volume := by
      have h1 : Integrable (fun x : ℝ => Real.exp (-(δ / 4) * x ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by positivity)
      have hprod : Integrable (fun p : ℝ × ℝ => M * (Real.exp (-(δ / 4) * p.1 ^ 2) * Real.exp (-(δ / 4) * p.2 ^ 2))) volume := by
        rw [Measure.volume_eq_prod]
        exact (h1.mul_prod h1).const_mul M
      rw [← hmeas.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding] at hprod
      refine hprod.congr (ae_of_all _ fun z => ?_)
      simp only [Function.comp_def, Complex.measurableEquivRealProd_apply]
      rw [← Real.exp_add]; congr 2; ring
    exact hg_int.mono' hcont_f.aestronglyMeasurable (ae_of_all _ hnorm_bound)
  refine ⟨hf_int, ?_, ?_, ?_, ?_, ?_⟩
  · -- 2. sum_orig
    obtain ⟨M, _, hb⟩ := hbound_orig
    exact Summable.of_norm_bounded ((summable_exp_neg_sq_int_prod (by positivity : 0 < δ / 2)).mul_left M)
      fun p => hb p.1 p.2
  · -- 3. poisson_x₁
    intro k₂
    have hslice : (fun x₁ : ℝ => f (basisMap (x₁, (k₂ : ℝ)))) =
        fun x₁ : ℝ => Complex.exp (-A * (x₁ : ℂ) ^ 2 +
          (E - 2 * B * (k₂ : ℂ)) * (x₁ : ℂ) + (-D * (k₂ : ℂ) ^ 2 + F * (k₂ : ℂ) + G)) := by
      ext x₁; rw [hf_eq x₁ k₂]; congr 1; push_cast; ring
    have hslice_n : ∀ k₁ : ℤ, f (basisMap ((k₁ : ℝ), (k₂ : ℝ))) =
        Complex.exp (-A * (k₁ : ℂ) ^ 2 +
          (E - 2 * B * (k₂ : ℂ)) * (k₁ : ℂ) + (-D * (k₂ : ℂ) ^ 2 + F * (k₂ : ℂ) + G)) := fun k₁ => by
      have := congrFun hslice (k₁ : ℝ); simpa using this
    simp_rw [hslice_n]
    rw [hslice]
    exact poisson_1d_cexp_quadratic hA_re
  · -- 4. sum_mid: use schur_re_ge!
    have hδ' : 0 < δ * min (Real.pi ^ 2) 1 / (4 * (‖A‖ ^ 2 + ‖B‖ ^ 2 + 1)) := by
      have hmin : 0 < min (Real.pi ^ 2) 1 := lt_min (sq_pos_of_pos Real.pi_pos) one_pos
      positivity
    set δ' := δ * min (Real.pi ^ 2) 1 / (4 * (‖A‖ ^ 2 + ‖B‖ ^ 2 + 1))
    -- Bound ‖𝓕₁(m₁, x₂)‖ ≤ M' * exp(-δ' * (m₁² + x₂²))!
    have hmid_bound : ∃ M' > 0, ∀ m₁ x₂ : ℝ,
        ‖𝓕 (fun x₁ : ℝ => f (basisMap (x₁, x₂))) m₁‖ ≤ M' * Real.exp (-δ' * (m₁ ^ 2 + x₂ ^ 2)) := by
      -- Linear term in (m₁, x₂) has norm ≤ L * (|m₁| + |x₂|), absorbed into half of quadratic decay!
      set L := ‖F‖ + ‖E‖ * ‖B‖ / ‖A‖ + ‖E‖ * Real.pi / ‖A‖
      set C0 := ‖((Real.pi : ℂ) / A) ^ (1 / 2 : ℂ)‖ *
        Real.exp ((E ^ 2 / (4 * A) + G).re + L ^ 2 / (2 * δ'))
      refine ⟨C0 + 1, by positivity, fun m₁ x₂ => ?_⟩
      rw [hF1 x₂ m₁, norm_mul, Complex.norm_exp]
      -- Rewrite exponent as -(D x₂² - q² / A) + linear(m₁, x₂) + (E²/(4A) + G)!
      set q : ℂ := B * (x₂ : ℂ) + (Real.pi : ℂ) * Complex.I * (m₁ : ℂ)
      have hexp_eq : -(D - B ^ 2 / A) * (x₂ : ℂ) ^ 2 +
          (F - B * (E - 2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ)) / A) * (x₂ : ℂ) +
          ((E - 2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ)) ^ 2 / (4 * A) + G) =
          -(D * (x₂ : ℂ) ^ 2 - q ^ 2 / A) +
          ((F - E * B / A) * (x₂ : ℂ) - (E * (Real.pi : ℂ) * Complex.I / A) * (m₁ : ℂ)) +
          (E ^ 2 / (4 * A) + G) := by
        simp only [q]; field_simp [hAne]; ring
      rw [hexp_eq]
      have hschur := schur_re_ge hδ hpd m₁ x₂
      have hnorm_z0 : min (Real.pi ^ 2) 1 / (2 * (‖A‖ ^ 2 + ‖B‖ ^ 2 + 1)) * (m₁ ^ 2 + x₂ ^ 2) ≤
          ‖-q / A‖ ^ 2 + x₂ ^ 2 := by
        have hpi_m1 : Real.pi * |m₁| ≤ ‖A‖ * ‖-q / A‖ + ‖B‖ * |x₂| := by
          have hq_eq : (Real.pi : ℂ) * Complex.I * (m₁ : ℂ) = -A * (-q / A) - B * (x₂ : ℂ) := by
            simp only [q]; field_simp [hAne]; ring
          have h1 : ‖(Real.pi : ℂ) * Complex.I * (m₁ : ℂ)‖ = Real.pi * |m₁| := by
            simp [Real.pi_pos.le]
          rw [← h1, hq_eq]
          calc ‖-A * (-q / A) - B * (x₂ : ℂ)‖
              ≤ ‖-A * (-q / A)‖ + ‖B * (x₂ : ℂ)‖ := norm_sub_le _ _
            _ = ‖A‖ * ‖-q / A‖ + ‖B‖ * |x₂| := by simp
        have hsq_m1 : Real.pi ^ 2 * m₁ ^ 2 ≤ 2 * ‖A‖ ^ 2 * ‖-q / A‖ ^ 2 + 2 * ‖B‖ ^ 2 * x₂ ^ 2 := by
          have h1 : (Real.pi * |m₁|) ^ 2 ≤ (‖A‖ * ‖-q / A‖ + ‖B‖ * |x₂|) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hpi_m1 2
          have h2 : (‖A‖ * ‖-q / A‖ + ‖B‖ * |x₂|) ^ 2 ≤
              2 * (‖A‖ * ‖-q / A‖) ^ 2 + 2 * (‖B‖ * |x₂|) ^ 2 := by
            nlinarith [sq_nonneg (‖A‖ * ‖-q / A‖ - ‖B‖ * |x₂|)]
          have h3 : (Real.pi * |m₁|) ^ 2 = Real.pi ^ 2 * m₁ ^ 2 := by rw [mul_pow, sq_abs]
          have h4 : (‖B‖ * |x₂|) ^ 2 = ‖B‖ ^ 2 * x₂ ^ 2 := by rw [mul_pow, sq_abs]
          rw [h3] at h1; rw [mul_pow, h4] at h2; linarith
        have hden : 0 < 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2 + 1) := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        have hm1 : min (Real.pi ^ 2) 1 * m₁ ^ 2 ≤ Real.pi ^ 2 * m₁ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
        have hx2 : min (Real.pi ^ 2) 1 * x₂ ^ 2 ≤ 1 * x₂ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
        nlinarith [sq_nonneg ‖-q / A‖, sq_nonneg x₂, sq_nonneg ‖A‖, sq_nonneg ‖B‖]
      have hquad_re : 2 * δ' * (m₁ ^ 2 + x₂ ^ 2) ≤ (D * (x₂ : ℂ) ^ 2 - q ^ 2 / A).re := by
        have h1 : 2 * δ' * (m₁ ^ 2 + x₂ ^ 2) =
            δ * (min (Real.pi ^ 2) 1 / (2 * (‖A‖ ^ 2 + ‖B‖ ^ 2 + 1)) * (m₁ ^ 2 + x₂ ^ 2)) := by
          simp only [δ']
          have hpos_den : ‖A‖ ^ 2 + ‖B‖ ^ 2 + 1 ≠ 0 := by positivity
          field_simp [hpos_den]
          ring
        rw [h1]
        exact (mul_le_mul_of_nonneg_left hnorm_z0 hδ.le).trans hschur
      have hlin_re : (((F - E * B / A) * (x₂ : ℂ) - (E * (Real.pi : ℂ) * Complex.I / A) * (m₁ : ℂ)).re) ≤
          L * (|x₂| + |m₁|) := by
        calc (((F - E * B / A) * (x₂ : ℂ) - (E * (Real.pi : ℂ) * Complex.I / A) * (m₁ : ℂ)).re)
            ≤ ‖(F - E * B / A) * (x₂ : ℂ) - (E * (Real.pi : ℂ) * Complex.I / A) * (m₁ : ℂ)‖ :=
              Complex.re_le_norm _
          _ ≤ ‖(F - E * B / A) * (x₂ : ℂ)‖ + ‖(E * (Real.pi : ℂ) * Complex.I / A) * (m₁ : ℂ)‖ :=
              norm_sub_le _ _
          _ = ‖F - E * B / A‖ * |x₂| + ‖E * (Real.pi : ℂ) * Complex.I / A‖ * |m₁| := by
              simp
          _ ≤ L * |x₂| + L * |m₁| := by
              have h1 : ‖F - E * B / A‖ ≤ L := by
                calc ‖F - E * B / A‖ ≤ ‖F‖ + ‖E * B / A‖ := norm_sub_le _ _
                  _ = ‖F‖ + ‖E‖ * ‖B‖ / ‖A‖ := by simp
                  _ ≤ L := by simp only [L]; linarith [show 0 ≤ ‖E‖ * Real.pi / ‖A‖ by positivity]
              have h2 : ‖E * (Real.pi : ℂ) * Complex.I / A‖ ≤ L := by
                have heq : ‖E * (Real.pi : ℂ) * Complex.I / A‖ = ‖E‖ * Real.pi / ‖A‖ := by
                  simp [abs_of_pos Real.pi_pos]
                rw [heq]; simp only [L]
                linarith [norm_nonneg F, show 0 ≤ ‖E‖ * ‖B‖ / ‖A‖ by positivity]
              linarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg x₂),
                mul_le_mul_of_nonneg_right h2 (abs_nonneg m₁)]
          _ = L * (|x₂| + |m₁|) := by ring
      have hlin_abs : L * (|x₂| + |m₁|) ≤ δ' * (m₁ ^ 2 + x₂ ^ 2) + L ^ 2 / (2 * δ') := by
        have h1 : 0 ≤ (δ' * |x₂| - L / 2) ^ 2 + (δ' * |m₁| - L / 2) ^ 2 := by positivity
        have h2 : 0 ≤ ((δ' * |x₂| - L / 2) ^ 2 + (δ' * |m₁| - L / 2) ^ 2) / δ' :=
          div_nonneg h1 hδ'.le
        have h3 : ((δ' * |x₂| - L / 2) ^ 2 + (δ' * |m₁| - L / 2) ^ 2) / δ' =
            δ' * (m₁ ^ 2 + x₂ ^ 2) - L * (|x₂| + |m₁|) + L ^ 2 / (2 * δ') := by
          have hsx : |x₂| ^ 2 = x₂ ^ 2 := sq_abs x₂
          have hsm : |m₁| ^ 2 = m₁ ^ 2 := sq_abs m₁
          field_simp [hδ'.ne']
          ring_nf
          rw [hsx, hsm]
          ring
        linarith
      have htot_re : (-(D * (x₂ : ℂ) ^ 2 - q ^ 2 / A) +
          ((F - E * B / A) * (x₂ : ℂ) - (E * (Real.pi : ℂ) * Complex.I / A) * (m₁ : ℂ)) +
          (E ^ 2 / (4 * A) + G)).re ≤
          (E ^ 2 / (4 * A) + G).re + L ^ 2 / (2 * δ') + (-δ' * (m₁ ^ 2 + x₂ ^ 2)) := by
        simp only [add_re, neg_re]
        linarith
      calc ‖((Real.pi : ℂ) / A) ^ (1 / 2 : ℂ)‖ *
            Real.exp ((-(D * (x₂ : ℂ) ^ 2 - q ^ 2 / A) +
              ((F - E * B / A) * (x₂ : ℂ) - (E * (Real.pi : ℂ) * Complex.I / A) * (m₁ : ℂ)) +
              (E ^ 2 / (4 * A) + G)).re)
          ≤ ‖((Real.pi : ℂ) / A) ^ (1 / 2 : ℂ)‖ *
            Real.exp ((E ^ 2 / (4 * A) + G).re + L ^ 2 / (2 * δ') + (-δ' * (m₁ ^ 2 + x₂ ^ 2))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htot_re) (norm_nonneg _)
        _ = C0 * Real.exp (-δ' * (m₁ ^ 2 + x₂ ^ 2)) := by rw [Real.exp_add]; simp only [C0]; ring
        _ ≤ (C0 + 1) * Real.exp (-δ' * (m₁ ^ 2 + x₂ ^ 2)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    obtain ⟨M', _, hmb⟩ := hmid_bound
    exact Summable.of_norm_bounded ((summable_exp_neg_sq_int_prod hδ').mul_left M')
      fun p => hmb p.1 p.2
  · -- 5. poisson_x₂
    intro m₁
    have hfn : (fun x₂ : ℝ => 𝓕 (fun x₁ : ℝ => f (basisMap (x₁, x₂))) (m₁ : ℝ)) =
        fun x₂ : ℝ => ((Real.pi : ℂ) / A) ^ (1 / 2 : ℂ) *
          Complex.exp (-(D - B ^ 2 / A) * (x₂ : ℂ) ^ 2 +
            (F - B * (E - 2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ)) / A) * (x₂ : ℂ) +
            ((E - 2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ)) ^ 2 / (4 * A) + G)) := by
      ext x₂; exact hF1 x₂ m₁
    rw [hfn]
    have hF_const : ∀ m₂ : ℤ,
        𝓕 (fun x₂ : ℝ => ((Real.pi : ℂ) / A) ^ (1 / 2 : ℂ) *
          Complex.exp (-(D - B ^ 2 / A) * (x₂ : ℂ) ^ 2 +
            (F - B * (E - 2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ)) / A) * (x₂ : ℂ) +
            ((E - 2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ)) ^ 2 / (4 * A) + G))) (m₂ : ℝ) =
        ((Real.pi : ℂ) / A) ^ (1 / 2 : ℂ) *
          𝓕 (fun x₂ : ℝ => Complex.exp (-(D - B ^ 2 / A) * (x₂ : ℂ) ^ 2 +
            (F - B * (E - 2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ)) / A) * (x₂ : ℂ) +
            ((E - 2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ)) ^ 2 / (4 * A) + G))) (m₂ : ℝ) := by
      intro m₂
      simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x₂ => by ring)
    simp_rw [hF_const]
    simp_rw [hF1]
    rw [tsum_mul_left, tsum_mul_left]
    congr 1
    simpa only [Complex.ofReal_intCast] using poisson_1d_cexp_quadratic hD'_re
  · -- 6. sum_dual: directly from h_dual via dualEquiv.symm and eisensteinFourier_eq_iterated!
    refine (h_dual.comp_injective dualEquiv.symm.injective).congr fun p => ?_
    dsimp only [Function.comp_def]
    rw [eisensteinFourier_eq_iterated hf_int]
    have hb_eq : (dualEquiv.symm p).b = p.1 := rfl
    have hab_eq : (dualEquiv.symm p).a - (dualEquiv.symm p).b = p.2 := add_sub_cancel_left p.1 p.2
    rw [hab_eq, hb_eq]

end EisensteinInt
end QuasiRiemannHypothesis

