import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedPrimeAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedEulerLine
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.OneSidedRightEdgeError
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorContourResidues

/-!
# The signed contour bound for the exact smoothed prime count

The same right-error precision is used for the selected split and its
residue identity. The two horizontal edges and both infinite tails are
charged together, and the finite right-edge discrepancy is charged once.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedSignedAverage

open Complex MeasureTheory Set
open OneSidedPerronInversion (eulerPoint eulerPoint_re eulerPoint_im)
open OneSidedRectangleIntegral (rectIntegral)
open scoped Interval BigOperators

private theorem line_point (x t : ℝ) : (x : ℂ)+t*I = ⟨x,t⟩ := by
  apply Complex.ext <;> simp [Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im]

private theorem integral_line_split {f : ℝ → ℂ} (hf : Integrable f) (T : ℝ) :
    (∫ t : ℝ, f t) = (∫ t in -T..T, f t)+(∫ t : ℝ in Ioi T, f t)+
      (∫ t : ℝ in Ioi T, f (-t)) := by
  rw [integral_comp_neg_Ioi, intervalIntegral.integral_interval_add_Ioi hf.integrableOn hf.integrableOn]
  rw [_root_.add_comm, intervalIntegral.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn]

/-- Rearrange the counterclockwise identity with a prescribed main term.
Charge each signed edge and tail by its norm before normalizing by
the Euler-line factor. -/
theorem signed_centered_integral_budget {g : ℂ → ℂ} {f : ℝ → ℂ} {c T : ℝ} {res main : ℂ}
    (hf : Integrable f) (hg : IntervalIntegrable (fun t : ℝ => g (eulerPoint t)) volume (-T) T)
    (hsign : rectIntegral g c 2 (-T) T = -((2 : ℂ)*Real.pi*I)*(res-main))
    (hright : ‖∫ t in -T..T, g (eulerPoint t)-f t‖ < 1)
    (hoth :
      ‖∫ x : ℝ in c..2, g ⟨x,T⟩‖+‖∫ x : ℝ in c..2, g ⟨x,-T⟩‖+
      ‖∫ t : ℝ in Ioi T, f t‖+‖∫ t : ℝ in Ioi T, f (-t)‖ < 1) :
    ‖(∫ t : ℝ, f t)/((2*Real.pi : ℝ) : ℂ)-main‖ ≤
      ‖res‖+(‖∫ t in -T..T, g ⟨c,t⟩‖+2)/(2*Real.pi) := by
  let C := 2*Real.pi
  let left := ∫ t in -T..T, g ⟨c,t⟩
  let right := ∫ t in -T..T, g (eulerPoint t)
  let top := ∫ x : ℝ in c..2, g ⟨x,T⟩
  let bottom := ∫ x : ℝ in c..2, g ⟨x,-T⟩
  let bulk := ∫ t in -T..T, f t
  let tail₁ := ∫ t : ℝ in Ioi T, f t
  let tail₂ := ∫ t : ℝ in Ioi T, f (-t)
  have hC : 0 < C := by unfold C; positivity
  have hsign' : bottom-top+I*right-I*left = -(C : ℂ)*I*(res-main) := by
    simpa only [rectIntegral, line_point, eulerPoint, left,right,top,bottom,C,
      Complex.ofReal_mul,Complex.ofReal_ofNat,neg_mul] using hsign
  have hsolve : right-(C : ℂ)*main = left+I*(bottom-top)-(C : ℂ)*res := by
    linear_combination -I*hsign'+(right-left+(C : ℂ)*(res-main))*Complex.I_mul_I
  have hR : ‖right-(C : ℂ)*main‖ ≤ ‖left‖+(‖bottom‖+‖top‖)+C*‖res‖ := by
    rw [hsolve]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC]
    have h1 := norm_add_le left (I*(bottom-top))
    rw [norm_mul,Complex.norm_I,MulOneClass.one_mul] at h1
    linarith only [h1,norm_sub_le bottom top]
  rw [intervalIntegral.integral_sub hg hf.intervalIntegrable] at hright
  change ‖right-bulk‖ < 1 at hright
  have hb : ‖bulk-(C : ℂ)*main‖ ≤ ‖right-(C : ℂ)*main‖+‖right-bulk‖ := by
    calc
      _ = ‖(right-(C : ℂ)*main)-(right-bulk)‖ := congrArg norm (by ring)
      _ ≤ _ := norm_sub_le _ _
  have hfull : ‖(∫ t : ℝ, f t)-(C : ℂ)*main‖ ≤ ‖bulk-(C : ℂ)*main‖+‖tail₁‖+‖tail₂‖ := by
    rw [integral_line_split hf T]
    change ‖bulk+tail₁+tail₂-(C : ℂ)*main‖ ≤ _
    rw [show bulk+tail₁+tail₂-(C : ℂ)*main =
      bulk-(C : ℂ)*main+tail₁+tail₂ by ring]
    linarith only [norm_add_le (bulk-(C : ℂ)*main) tail₁,
      norm_add_le (bulk-(C : ℂ)*main+tail₁) tail₂]
  change ‖top‖+‖bottom‖+‖tail₁‖+‖tail₂‖ < 1 at hoth
  have hp : ‖(∫ t : ℝ, f t)-(C : ℂ)*main‖ ≤ C*‖res‖+‖left‖+2 := by
    linarith only [hfull,hb,hR,hright,hoth]
  change ‖(∫ t : ℝ, f t)/(C : ℂ)-main‖ ≤ ‖res‖+(‖left‖+2)/C
  have hC₀ : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  rw [show (∫ t : ℝ, f t)/(C : ℂ)-main =
      ((∫ t : ℝ, f t)-(C : ℂ)*main)/(C : ℂ) by field_simp [hC₀] ]
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC]
  apply (div_le_iff₀ hC).2
  calc
    _ ≤ C*‖res‖+‖left‖+2 := hp
    _ = _ := by field_simp; ring

/-- The corresponding bound when the contour has no main term. -/
theorem signed_integral_budget {g : ℂ → ℂ} {f : ℝ → ℂ} {c T : ℝ} {res : ℂ}
    (hf : Integrable f) (hg : IntervalIntegrable (fun t : ℝ => g (eulerPoint t)) volume (-T) T)
    (hsign : rectIntegral g c 2 (-T) T = -((2 : ℂ)*Real.pi*I)*res)
    (hright : ‖∫ t in -T..T, g (eulerPoint t)-f t‖ < 1)
    (hoth :
      ‖∫ x : ℝ in c..2, g ⟨x,T⟩‖+‖∫ x : ℝ in c..2, g ⟨x,-T⟩‖+
      ‖∫ t : ℝ in Ioi T, f t‖+‖∫ t : ℝ in Ioi T, f (-t)‖ < 1) :
    ‖(∫ t : ℝ, f t)/((2*Real.pi : ℝ) : ℂ)‖ ≤
      ‖res‖+(‖∫ t in -T..T, g ⟨c,t⟩‖+2)/(2*Real.pi) := by
  simpa only [_root_.sub_zero] using
    signed_centered_integral_budget (main := 0) hf hg
      (by simpa only [_root_.sub_zero] using hsign) hright hoth

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedSignedAverage
