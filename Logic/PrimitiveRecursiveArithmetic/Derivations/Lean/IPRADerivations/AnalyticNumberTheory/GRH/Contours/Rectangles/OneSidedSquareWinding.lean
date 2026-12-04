import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedRectangleIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The normalized square around a simple pole

Opposite edges cancel the odd component pointwise. Each surviving
component is the elementary arctangent integral.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedSquareWinding

open Complex MeasureTheory OneSidedRectangleIntegral
open scoped Interval

private theorem horizontal_inv_integrable {t : ℝ} (ht : t ≠ 0) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ)+(t : ℂ)*I)⁻¹) volume (-1) 1 := by
  apply Continuous.intervalIntegrable
  apply (continuous_ofReal.add continuous_const).inv₀
  intro x h
  exact ht (by simpa [add_im,mul_im] using congrArg Complex.im h)

private theorem vertical_inv_integrable {x : ℝ} (hx : x ≠ 0) :
    IntervalIntegrable (fun t : ℝ => ((x : ℂ)+(t : ℂ)*I)⁻¹) volume (-1) 1 := by
  apply Continuous.intervalIntegrable
  apply (continuous_const.add (continuous_ofReal.mul continuous_const)).inv₀
  intro t h
  exact hx (by simpa [add_re,mul_re] using congrArg Complex.re h)

private theorem horizontal_inv_difference (x : ℝ) :
    ((x : ℂ)+((-1 : ℝ) : ℂ)*I)⁻¹-((x : ℂ)+(1 : ℂ)*I)⁻¹ =
      I*((2/(1+x^2) : ℝ) : ℂ) := by
  have hr : x*x+1 = 1+x^2 := by ring
  apply Complex.ext
  · rw [mul_re,I_re,I_im,ofReal_re,ofReal_im]
    norm_num [sub_re,inv_re,normSq_apply,add_re,add_im,Complex.mul_re,mul_im,hr]
  · rw [mul_im,I_re,I_im,ofReal_re,ofReal_im]
    norm_num [sub_im,inv_im,normSq_apply,add_im,add_re,Complex.mul_im,mul_re,hr]
    ring

private theorem vertical_inv_difference (t : ℝ) :
    ((1 : ℂ)+(t : ℂ)*I)⁻¹-(((-1 : ℝ) : ℂ)+(t : ℂ)*I)⁻¹ =
      ((2/(1+t^2) : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [ofReal_re]
    norm_num [sub_re,inv_re,normSq_apply,add_re,add_im,mul_re,mul_im,pow_two]
    ring
  · rw [ofReal_im]
    norm_num [sub_im,inv_im,normSq_apply,add_im,mul_im,add_re,mul_re]

private theorem integral_double_arctan :
    (∫ x : ℝ in (-1)..1, 2/(1+x^2)) = Real.pi := by
  simp_rw [_root_.div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_one_add_sq,
    Real.arctan_neg,Real.arctan_one]
  ring

/-- The counterclockwise integral of the reciprocal around the unit square. -/
theorem unit_square_inv_integral :
    rectIntegral (fun z : ℂ => z⁻¹) (-1) 1 (-1) 1 = (2 : ℂ)*Real.pi*Complex.I := by
  let l := fun x : ℝ => ((x : ℂ)+((-1 : ℝ) : ℂ)*I)⁻¹
  let u := fun x : ℝ => ((x : ℂ)+(1 : ℂ)*I)⁻¹
  let r := fun t : ℝ => ((1 : ℂ)+(t : ℂ)*I)⁻¹
  let s := fun t : ℝ => (((-1 : ℝ) : ℂ)+(t : ℂ)*I)⁻¹
  have hl : IntervalIntegrable l volume (-1) 1 := horizontal_inv_integrable (by norm_num)
  have hu : IntervalIntegrable u volume (-1) 1 := horizontal_inv_integrable (by norm_num)
  have hr : IntervalIntegrable r volume (-1) 1 := vertical_inv_integrable (by norm_num)
  have hs : IntervalIntegrable s volume (-1) 1 := vertical_inv_integrable (by norm_num)
  have hH : (∫ x in (-1)..1, l x)-(∫ x in (-1)..1, u x) = I*Real.pi := by
    rw [← intervalIntegral.integral_sub hl hu]
    simp_rw [l,u,horizontal_inv_difference]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,integral_double_arctan]
  have hV : (∫ t in (-1)..1, r t)-(∫ t in (-1)..1, s t) = Real.pi := by
    rw [← intervalIntegral.integral_sub hr hs]
    simp_rw [r,s,vertical_inv_difference]
    rw [intervalIntegral.integral_ofReal,integral_double_arctan]
  change (∫ x in (-1)..1, l x)-(∫ x in (-1)..1, u x) + I*(∫ t in (-1)..1, r t) -
    I*(∫ t in (-1)..1, s t) = _
  rw [hH]
  calc
    _ = I*Real.pi+I*((∫ t in (-1)..1, r t)-(∫ t in (-1)..1, s t)) := by ring
    _ = _ := by rw [hV]; ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedSquareWinding
