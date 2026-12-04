import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.PositiveRealDerivative
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# A quantitative modulus bound on a holomorphic zero-free disk

A primitive of the logarithmic derivative gives a holomorphic logarithm on
the disk. Harnack's inequality then bounds the loss from its center.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeDiskMargin

open Metric Set

private theorem exists_log_on_ball (f : ℂ → ℂ) {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hnz : ∀ z ∈ ball (0 : ℂ) R, f z ≠ 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R, Complex.exp (G z) = f z := by
  have ha : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  obtain ⟨g,hg⟩ := ((hf.deriv isOpen_ball).div hf hnz).isExactOn_ball
  let G := fun z => g z-g 0+Complex.log (f 0)
  have hG (z : ℂ) (hz : z ∈ ball 0 R) : HasDerivAt G (deriv f z/f z) z :=
    ((hg z hz).sub_const (g 0)).add_const (Complex.log (f 0))
  refine ⟨G,fun z hz => (hG z hz).differentiableAt.differentiableWithinAt,?_⟩
  let W := fun z => Complex.exp (-G z)*f z
  have hW (z : ℂ) (hz : z ∈ ball 0 R) : HasDerivAt W 0 z := by
    have hd := (((hG z hz).neg).cexp).mul
      ((hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt)
    have he : Complex.exp (-G z) * -(deriv f z/f z) * f z +
        Complex.exp (-G z) * deriv f z = 0 := by
      field_simp [hnz z hz] <;> ring
    change HasDerivAt W (Complex.exp (-G z) * -(deriv f z/f z) * f z +
      Complex.exp (-G z) * deriv f z) z at hd
    rwa [he] at hd
  have hWzero : W 0 = 1 := by
    simp only [W,G,sub_self,zero_add,Complex.exp_neg,Complex.exp_log (hnz 0 ha)]
    exact inv_mul_cancel₀ (hnz 0 ha)
  intro z hz
  have hconstant := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected
    (fun z hz => (hW z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hW z hz).deriv) hz ha
  have h : (Complex.exp (G z))⁻¹*f z = 1 := by
    simpa only [W,Complex.exp_neg] using hconstant.trans hWzero
  exact (inv_mul_eq_one₀ (Complex.exp_ne_zero _)).1 h

/-- Given an upper bound and a positive center value, Harnack bounds
the loss of modulus in logarithmic scale at every interior point. -/
theorem log_ratio_le (f : ℂ → ℂ) {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hnz : ∀ z ∈ ball (0 : ℂ) R, f z ≠ 0)
    (hMbound : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ M)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    Real.log (M/‖f z‖) ≤ (R+‖z‖)/(R-‖z‖)*Real.log (M/‖f 0‖) := by
  obtain ⟨G,hd,hG⟩ := exists_log_on_ball f hR hf hnz
  let V := fun w => (Real.log M : ℂ)-G w
  have hV (w : ℂ) (hw : w ∈ ball 0 R) : (V w).re = Real.log (M/‖f w‖) := by
    have h := congrArg (fun a : ℂ => Real.log ‖a‖) (hG w hw)
    simp only [Complex.norm_exp,Real.log_exp] at h
    simp only [V,Complex.sub_re,Complex.ofReal_re,h,
      Real.log_div hM.ne' (norm_pos_iff.mpr (hnz w hw)).ne']
  have hVp (w : ℂ) (hw : w ∈ ball 0 R) : 0 ≤ (V w).re := by
    rw [hV w hw]
    exact Real.log_nonneg ((le_div_iff₀ (norm_pos_iff.mpr (hnz w hw))).2
      (by simpa using hMbound w hw))
  have hb := PositiveRealDerivative.re_le_harnack V hR ((differentiableOn_const _).sub hd) hVp hz
  rwa [hV z hz,hV 0 (mem_ball_self hR)] at hb

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeDiskMargin
