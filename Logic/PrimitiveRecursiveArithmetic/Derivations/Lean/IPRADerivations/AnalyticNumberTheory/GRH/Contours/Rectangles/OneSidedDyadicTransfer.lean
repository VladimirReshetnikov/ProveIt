import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedCharacterTransfer
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Binary floors for the original comparator

Take the two-cutoff character difference before applying the binary
floors. The remaining floor error is bounded by two units, with the
same signed convention as the report and the object endpoint.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedDyadicTransfer

open OneSidedCharacterTransfer (comparator comparator_positive HasCharacterBounds log_comparator_difference_le)

/-- Twice the lower-cutoff floor subtracted from the upper-cutoff floor. -/
def dyadicDifference (X Y : ℕ) : ℤ := (Nat.log 2 X : ℤ) - 2*(Nat.log 2 Y : ℤ)

private theorem floor_bounds (A : ℕ) (hA : 0 < A) :
    (Nat.log 2 A : ℝ) ≤ Real.logb 2 A ∧ Real.logb 2 A < (Nat.log 2 A : ℝ)+1 := by
  rw [← Real.natFloor_logb_natCast 2 A]
  exact ⟨Nat.floor_le (Real.logb_nonneg (by norm_num) (by exact_mod_cast hA)), Nat.lt_floor_add_one _⟩

/-- Taking the two binary floors adds at most two to the absolute error. -/
theorem abs_dyadic_le (X Y : ℕ) (hX : 0 < X) (hY : 0 < Y) :
    |(dyadicDifference X Y : ℝ)| ≤ |(Real.log X - 2*Real.log Y)/Real.log 2|+2 := by
  obtain ⟨hx₁,hx₂⟩ := floor_bounds X hX
  obtain ⟨hy₁,hy₂⟩ := floor_bounds Y hY
  let u := Real.logb 2 X - 2*Real.logb 2 Y
  have hu : u = (Real.log X - 2*Real.log Y)/Real.log 2 := by
    simp only [u, Real.logb]
    ring
  unfold dyadicDifference
  push_cast
  rw [← hu]
  have herr : |(Nat.log 2 X : ℝ) - 2*Nat.log 2 Y - u| ≤ 2 := by
    apply abs_le.2
    dsimp only [u]
    constructor <;> linarith
  calc
    _ = |u + ((Nat.log 2 X : ℝ) - 2*Nat.log 2 Y - u)| := by ring_nf
    _ ≤ |u| + |(Nat.log 2 X : ℝ) - 2*Nat.log 2 Y - u| := abs_add_le _ _
    _ ≤ _ := by linarith only [herr]

private theorem log_two_gt_half : (1 : ℝ)/2 < Real.log 2 := by
  have h := Real.log_lt_sub_one_of_pos (x := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
  rw [Real.log_inv] at h
  linarith only [h]

private theorem scale_ge_two {m n : ℕ} {L : ℝ} (hm : 0 < m) (hn : 100 ≤ n) (hL : 1 ≤ L) :
    (2 : ℝ) ≤ (m : ℝ)*Real.sqrt n*L^2 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hS : (2 : ℝ) ≤ Real.sqrt n := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), Real.sqrt_nonneg (n : ℝ)]
  have hLS : 1 ≤ L^2 := by nlinarith
  calc
    _ ≤ Real.sqrt n := hS
    _ ≤ (m : ℝ)*Real.sqrt n := by simpa using mul_le_mul_of_nonneg_right hm' (Real.sqrt_nonneg _)
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hLS (by positivity : 0 ≤ (m : ℝ)*Real.sqrt n)

/-- The two individual-character bounds imply the report’s signed floor
bound for the original gcd product. -/
theorem comparator_dyadic_bound (m n : ℕ) (L : ℝ) (hm : 0 < m) (hn : 100 ≤ n) (hL : 1 ≤ L)
    (hc : HasCharacterBounds m n 6500 L) :
    |(dyadicDifference (comparator m (2*n)) (comparator m n) : ℝ)| ≤ 45501*m*Real.sqrt n*L^2 := by
  let W := (m : ℝ)*Real.sqrt n*L^2
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have h2W : 2 ≤ W := scale_ge_two hm hn hL
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : Real.sqrt (2 : ℝ) < 3/2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have hr : (2+Real.sqrt 2)/Real.log 2 ≤ 7 := by
    apply (div_le_iff₀ hlog).2
    linarith [log_two_gt_half]
  have hcharacter := log_comparator_difference_le m n 6500 L hm hc
  have hp : (6500 : ℝ)*(2+Real.sqrt 2)*(m : ℝ)*Real.sqrt n*L^2 =
      (2+Real.sqrt 2)*(6500*W) := by dsimp only [W]; ring
  rw [hp] at hcharacter
  calc
    _ ≤ |(Real.log (comparator m (2*n) : ℝ)-2*Real.log (comparator m n : ℝ))/Real.log 2|+2 :=
      abs_dyadic_le _ _ (comparator_positive _ _) (comparator_positive _ _)
    _ ≤ (2+Real.sqrt 2)/Real.log 2*(6500*W)+2 := by
      rw [abs_div, abs_of_pos hlog]
      have hdiv := div_le_div_of_nonneg_right hcharacter hlog.le
      rw [show (2+Real.sqrt 2)*(6500*W)/Real.log 2 = (2+Real.sqrt 2)/Real.log 2*(6500*W) by ring] at hdiv
      linarith only [hdiv]
    _ ≤ 7*(6500*W)+2 := by
      have hmul := mul_le_mul_of_nonneg_right hr (show 0 ≤ 6500*W by positivity)
      linarith only [hmul]
    _ ≤ _ := by dsimp only [W] at *; linarith only [h2W]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedDyadicTransfer
