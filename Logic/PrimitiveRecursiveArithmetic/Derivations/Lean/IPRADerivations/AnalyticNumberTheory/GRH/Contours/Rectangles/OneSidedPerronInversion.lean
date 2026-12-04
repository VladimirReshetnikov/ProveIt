import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# The scalar Perron kernel for the one-sided smoothing

On the line of real part two, Fourier inversion of the difference
of two one-sided exponential densities gives the exact positive-part
weight. The density is continuous at zero, so the same formula covers
the transition at one.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedPerronInversion

open Complex MeasureTheory Real Set
open scoped FourierTransform RealInnerProductSpace

/-- The report's vertical Euler line. -/
def eulerPoint (t : ℝ) : ℂ := (2 : ℂ)+(t : ℂ)*I

@[simp] theorem eulerPoint_re (t : ℝ) : (eulerPoint t).re = 2 := by
  simp [eulerPoint, Complex.add_re, Complex.mul_re]

@[simp] theorem eulerPoint_im (t : ℝ) : (eulerPoint t).im = t := by
  simp [eulerPoint, Complex.add_im, Complex.mul_im]

theorem eulerPoint_ne_zero (t : ℝ) : eulerPoint t ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  norm_num at hh

theorem eulerPoint_add_one_ne_zero (t : ℝ) : eulerPoint t+1 ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  norm_num [Complex.add_re] at hh

private noncomputable def density (u : ℝ) : ℂ :=
  Complex.exp (-(2 : ℂ)*(max 0 u : ℝ))-Complex.exp (-(3 : ℂ)*(max 0 u : ℝ))

private theorem continuous_density : Continuous density := by
  unfold density
  fun_prop

private theorem density_indicator :
    density = (Ioi (0 : ℝ)).indicator (fun u : ℝ =>
      Complex.exp (-(2 : ℂ)*(u : ℂ))-Complex.exp (-(3 : ℂ)*(u : ℂ))) := by
  funext u
  by_cases hu : 0 < u
  · simp [density, max_eq_right hu.le, hu]
  · simp [density, max_eq_left (le_of_not_gt hu), hu]

private theorem integrable_density : Integrable density := by
  rw [density_indicator, integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_exp_mul_complex_Ioi (a := -(2 : ℂ)) (by norm_num) 0).sub
    (integrableOn_exp_mul_complex_Ioi (a := -(3 : ℂ)) (by norm_num) 0)

private theorem fourier_density (v : ℝ) :
    𝓕 density v = (eulerPoint (2*Real.pi*v)*(eulerPoint (2*Real.pi*v)+1))⁻¹ := by
  let t := 2*Real.pi*v
  let p := eulerPoint t
  have h₂ : (-(p : ℂ)).re < 0 := by norm_num [p]
  have h₃ : (-(p+1)).re < 0 := by norm_num [Complex.add_re, p]
  rw [fourier_eq', density_indicator]
  have hsplit : (fun u : ℝ => Complex.exp ((↑(-2*Real.pi*⟪u,v⟫) : ℂ)*I) •
        (Ioi (0 : ℝ)).indicator (fun x : ℝ =>
          Complex.exp (-(2 : ℂ)*(x : ℂ))-Complex.exp (-(3 : ℂ)*(x : ℂ))) u) =
      (Ioi (0 : ℝ)).indicator (fun u : ℝ =>
        Complex.exp (-p*(u : ℂ))-Complex.exp (-(p+1)*(u : ℂ))) := by
    funext u
    by_cases hu : 0 < u
    · have hm : u ∈ Ioi (0 : ℝ) := hu
      simp only [Set.indicator_of_mem hm, smul_eq_mul, mul_sub, ← Complex.exp_add]
      have hinner : ⟪u,v⟫ = u*v := Real.inner_apply ..
      rw [hinner]
      congr 1 <;> congr 1 <;> simp [p,t,eulerPoint, Complex.ofReal_mul] <;> ring
    · have hm : u ∉ Ioi (0 : ℝ) := hu
      simp only [Set.indicator_of_notMem hm, smul_zero]
  rw [hsplit, integral_indicator measurableSet_Ioi,
    integral_sub (integrableOn_exp_mul_complex_Ioi h₂ 0) (integrableOn_exp_mul_complex_Ioi h₃ 0),
    integral_exp_mul_complex_Ioi h₂, integral_exp_mul_complex_Ioi h₃]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, div_neg, neg_div, neg_neg]
  change 1/p-1/(p+1) = (p*(p+1))⁻¹
  field_simp [eulerPoint_ne_zero t, eulerPoint_add_one_ne_zero t, p]
  ring

theorem denominator_norm_lower (t : ℝ) :
    1+t^2 ≤ ‖eulerPoint t*(eulerPoint t+1)‖ := by
  have h₁ : ‖eulerPoint t‖^2 = 4+t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [eulerPoint_re,eulerPoint_im]
    ring
  have h₂ : ‖eulerPoint t+1‖^2 = 9+t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    simp only [eulerPoint_re,eulerPoint_im,Complex.one_re,Complex.one_im,add_zero]
    ring
  have hnorm : ‖eulerPoint t‖ ≤ ‖eulerPoint t+1‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [h₁,h₂]
    linarith
  rw [norm_mul]
  nlinarith only [mul_le_mul_of_nonneg_left hnorm (norm_nonneg (eulerPoint t)), h₁]

theorem integrable_inverse_denominator :
    Integrable (fun t : ℝ => (eulerPoint t*(eulerPoint t+1))⁻¹) := by
  apply integrable_inv_one_add_sq.mono'
  · apply Continuous.aestronglyMeasurable
    have hpoint : Continuous eulerPoint := by unfold eulerPoint; fun_prop
    exact (hpoint.mul (hpoint.add continuous_const)).inv₀
      (fun t => mul_ne_zero (eulerPoint_ne_zero t) (eulerPoint_add_one_ne_zero t))
  · apply Filter.Eventually.of_forall
    intro t
    rw [norm_inv]
    exact inv_anti₀ (by positivity) (denominator_norm_lower t)

private theorem integrable_fourier_density : Integrable (𝓕 density) := by
  have h : (𝓕 density) = fun v : ℝ =>
      (eulerPoint (2*Real.pi*v)*(eulerPoint (2*Real.pi*v)+1))⁻¹ :=
    funext fourier_density
  rw [h]
  exact integrable_inverse_denominator.comp_mul_left' (by positivity : (2*Real.pi : ℝ) ≠ 0)

theorem integrable_perron (x : ℝ) (hx : 0 < x) :
    Integrable (fun t : ℝ => (x : ℂ)^(eulerPoint t)/(eulerPoint t*(eulerPoint t+1))) := by
  apply (integrable_inverse_denominator.norm.const_mul (x^2)).mono'
  · apply Continuous.aestronglyMeasurable
    have hpoint : Continuous eulerPoint := by unfold eulerPoint; fun_prop
    have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have hc : Continuous (fun z : ℂ => (x : ℂ)^z) :=
      ((differentiable_id : Differentiable ℂ (id : ℂ → ℂ)).const_cpow (Or.inl hx')).continuous
    exact (hc.comp hpoint).div (hpoint.mul (hpoint.add continuous_const))
      (fun t => mul_ne_zero (eulerPoint_ne_zero t) (eulerPoint_add_one_ne_zero t))
  · apply Filter.Eventually.of_forall
    intro t
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, eulerPoint_re, norm_inv, div_eq_mul_inv]
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]

/-- The kernel on the full Euler line is the exact continuous Perron
weight, including its value at one. -/
theorem perron_inverse (x : ℝ) (hx : 0 < x) :
    (∫ t : ℝ, (x : ℂ)^(eulerPoint t)/(eulerPoint t*(eulerPoint t+1))) =
      (2 : ℂ)*Real.pi*(max (0 : ℝ) (1-1/x) : ℝ) := by
  let H := fun t : ℝ => Complex.exp (((t*Real.log x : ℝ) : ℂ)*I)*
    (eulerPoint t*(eulerPoint t+1))⁻¹
  have hInv := congrFun (continuous_density.fourierInv_fourier_eq
    integrable_density integrable_fourier_density) (Real.log x)
  rw [fourierInv_eq'] at hInv
  have hInt : (∫ v : ℝ, H (2*Real.pi*v)) = density (Real.log x) := by
    simpa only [H,fourier_density,smul_eq_mul,Real.inner_apply,mul_assoc] using hInv
  rw [MeasureTheory.Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.2 (show 0 < 2*Real.pi by positivity)),
    Complex.real_smul, Complex.ofReal_inv] at hInt
  have hscale : (∫ t : ℝ, H t) = (↑(2*Real.pi) : ℂ)*density (Real.log x) := by
    have ha : (↑(2*Real.pi) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    calc
      _ = (↑(2*Real.pi) : ℂ)*((↑(2*Real.pi) : ℂ)⁻¹*(∫ t : ℝ, H t)) := by
        rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      _ = _ := congrArg (fun z : ℂ => (↑(2*Real.pi) : ℂ)*z) hInt
  have hfactor (t : ℝ) : (x : ℂ)^(eulerPoint t) =
      (x : ℂ)^2*Complex.exp (((t*Real.log x : ℝ) : ℂ)*I) := by
    have hp2 : (x : ℂ)^(2 : ℂ) = (x : ℂ)^(2 : ℕ) := Complex.cpow_natCast _ 2
    rw [eulerPoint, Complex.cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), hp2,
      Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le]
    push_cast
    congr 2
    ring
  calc
    _ = ∫ t : ℝ, (x : ℂ)^2*H t := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by
        dsimp only
        simp only [H, hfactor, div_eq_mul_inv, mul_assoc]
    _ = (x : ℂ)^2 * ((↑(2*Real.pi) : ℂ)*density (Real.log x)) := by
      rw [MeasureTheory.integral_const_mul,hscale]
    _ = _ := by
      by_cases hx₁ : 1 ≤ x
      · have hlog : 0 ≤ Real.log x := Real.log_nonneg hx₁
        have hpay : 0 ≤ 1-1/x := sub_nonneg.mpr ((div_le_one hx).2 hx₁)
        rw [density,max_eq_right hlog,max_eq_right hpay]
        have hdecay (j : ℕ) :
            Complex.exp (-(j : ℂ)*(↑(Real.log x) : ℂ)) = ((x : ℂ)^j)⁻¹ := by
          rw [neg_mul, Complex.exp_neg, Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log hx]
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
          show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, hdecay, hdecay]
        push_cast
        field_simp [ofReal_ne_zero.mpr hx.ne']
      · have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.le (le_of_not_ge hx₁)
        have hpay : 1-1/x ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hx).2 (by linarith))
        rw [density,max_eq_left hlog,max_eq_left hpay]
        simp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedPerronInversion
