import IPRADerivations.AnalyticNumberTheory.GRH.OneSidedPrimeAverage
import IPRADerivations.AnalyticNumberTheory.GRH.OneSidedEulerLine
import IPRADerivations.AnalyticNumberTheory.GRH.OneSidedRightEdgeError
import IPRADerivations.AnalyticNumberTheory.GRH.QuarticTaylorContourResidues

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

/-- Rearrange the counterclockwise identity and charge each signed edge
and tail by its norm before normalizing by the Euler-line factor. -/
theorem signed_integral_budget {g : ℂ → ℂ} {f : ℝ → ℂ} {c T : ℝ} {res : ℂ}
    (hf : Integrable f) (hg : IntervalIntegrable (fun t : ℝ => g (eulerPoint t)) volume (-T) T)
    (hsign : rectIntegral g c 2 (-T) T = -((2 : ℂ)*Real.pi*I)*res)
    (hright : ‖∫ t in -T..T, g (eulerPoint t)-f t‖ < 1)
    (hoth :
      ‖∫ x : ℝ in c..2, g ⟨x,T⟩‖+‖∫ x : ℝ in c..2, g ⟨x,-T⟩‖+
      ‖∫ t : ℝ in Ioi T, f t‖+‖∫ t : ℝ in Ioi T, f (-t)‖ < 1) :
    ‖(∫ t : ℝ, f t)/((2*Real.pi : ℝ) : ℂ)‖ ≤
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
  have hsign' : bottom-top+I*right-I*left = -(C : ℂ)*I*res := by
    simpa only [rectIntegral, line_point, eulerPoint, left,right,top,bottom,C,
      Complex.ofReal_mul,Complex.ofReal_ofNat,neg_mul] using hsign
  have hsolve : right = left+I*(bottom-top)-(C : ℂ)*res := by
    linear_combination -I*hsign'+(right-left+(C : ℂ)*res)*Complex.I_mul_I
  have hR : ‖right‖ ≤ ‖left‖+(‖bottom‖+‖top‖)+C*‖res‖ := by
    rw [hsolve]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC]
    have h1 := norm_add_le left (I*(bottom-top))
    rw [norm_mul,Complex.norm_I,MulOneClass.one_mul] at h1
    linarith only [h1,norm_sub_le bottom top]
  rw [intervalIntegral.integral_sub hg hf.intervalIntegrable] at hright
  change ‖right-bulk‖ < 1 at hright
  have hb : ‖bulk‖ ≤ ‖right‖+‖right-bulk‖ := by
    calc
      _ ≤ ‖bulk-right‖+‖right‖ := norm_le_norm_sub_add bulk right
      _ = _ := by rw [norm_sub_rev bulk right,_root_.add_comm]
  have hfull : ‖∫ t : ℝ, f t‖ ≤ ‖bulk‖+‖tail₁‖+‖tail₂‖ := by
    rw [integral_line_split hf T]
    linarith only [norm_add_le bulk tail₁,norm_add_le (bulk+tail₁) tail₂]
  change ‖top‖+‖bottom‖+‖tail₁‖+‖tail₂‖ < 1 at hoth
  have hp : ‖∫ t : ℝ, f t‖ ≤ C*‖res‖+‖left‖+2 := by
    linarith only [hfull,hb,hR,hright,hoth]
  change ‖(∫ t : ℝ, f t)/(C : ℂ)‖ ≤ ‖res‖+(‖left‖+2)/C
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC]
  apply (div_le_iff₀ hC).2
  calc
    _ ≤ C*‖res‖+‖left‖+2 := hp
    _ = _ := by field_simp; ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedSignedAverage
