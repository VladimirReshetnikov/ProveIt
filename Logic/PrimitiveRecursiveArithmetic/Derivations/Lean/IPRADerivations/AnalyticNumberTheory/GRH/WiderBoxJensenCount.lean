import Mathlib.Analysis.Complex.JensenFormula

/-!
# Counting the nearby zeros in the report's wider-box estimate

Jensen's inequality at radii 7/4 and 15/8 bounds the number of nearby
zeros, including their multiplicities, in terms of the disk majorant.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WiderBoxJensenCount

open Metric Set MeromorphicOn

private theorem log_two_le :
    Real.log 2 ≤ 11*Real.log (15/14) := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ (15/14)^ (11 : ℕ) by norm_num)
  simpa only [Real.log_pow,Nat.cast_ofNat] using h

/-- The count on the inner disk includes every zero with its analytic order. -/
theorem count_le (f : ℂ → ℂ) {M : ℝ} (β : ℕ)
    (hM : 1 ≤ M) (hβ : 2*M ≤ (2 : ℝ)^β)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 (15/8)))
    (hcenter : 1/2 ≤ ‖f 0‖)
    (hbound : ∀ z ∈ sphere 0 (15/8), ‖f z‖ ≤ M) :
    (∑ᶠ z, divisor f (closedBall 0 (7/4)) z) ≤ (11 : ℤ)*β := by
  have hF : 0 < ‖f 0‖ := (by norm_num : (0 : ℝ) < 1/2).trans_le hcenter
  have hD : 0 < Real.log (15/14) := Real.log_pos (by norm_num)
  have hN := AnalyticOnNhd.sum_divisor_le (c := (0 : ℂ)) (r := (7/4 : ℝ)) (R := (15/8 : ℝ))
    (by norm_num) (by norm_num) hM (by simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 15/8)] using hf)
    (norm_pos_iff.mp hF) (by simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 15/8)] using hbound)
  have hN' : ((∑ᶠ z, divisor f (closedBall 0 (7/4)) z : ℤ) : ℝ) ≤
      Real.log (M/‖f 0‖)/Real.log (15/14) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 7/4),
      show (15/8 : ℝ) / (7/4) = 15/14 by norm_num] at hN
    exact hN
  have hF' : 0 < M/‖f 0‖ := div_pos (zero_lt_one.trans_le hM) hF
  have hquot : M/‖f 0‖ ≤ 2*M := by
    apply (div_le_iff₀ hF).2
    nlinarith only [mul_nonneg (zero_le_one.trans hM) (sub_nonneg.2 hcenter)]
  have hlog : Real.log (M/‖f 0‖) ≤ (β : ℝ)*Real.log 2 := by
    have h := Real.log_le_log hF' (hquot.trans hβ)
    rwa [Real.log_pow] at h
  have hreal : ((∑ᶠ z, divisor f (closedBall 0 (7/4)) z : ℤ) : ℝ) ≤ 11*(β : ℝ) := by
    refine hN'.trans ((div_le_iff₀ hD).2 (hlog.trans ?_))
    calc
      _ ≤ (β : ℝ)*(11*Real.log (15/14)) :=
        mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg _)
      _ = _ := by ring
  exact_mod_cast hreal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WiderBoxJensenCount
