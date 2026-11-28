import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The scalar estimates for the exact off-orbit integrand maximum.
Here t is the absolute signed determinant and R the adjacent eigenvalue
ratio. All the inequalities are given without division by a variable. -/
namespace FullIntegrand

noncomputable def gain (R t : ℝ) : ℝ := (1+R+(R-1)*t)/2

theorem large_gap {R t : ℝ} (hR : 1 ≤ R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) :
    R ^ (m+4) * t ^ (m+2) ≤ gain R t ^ (m+4) := by
  let B := (1+t)/2
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have h1 : t ≤ B := by dsimp [B]; linarith
  have h2 : t ≤ B ^ 2 := by dsimp [B]; nlinarith [sq_nonneg (1-t)]
  have h4 : t ^ 2 ≤ B ^ 4 := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul]
    exact pow_le_pow_left₀ ht0 h2 _
  have hpow : t ^ (m+2) ≤ B ^ (m+4) := by
    rw [pow_add, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ ht0 h1 _) h4 (sq_nonneg _) (pow_nonneg hB _)
  have hR0 := (show 0 ≤ R by linarith)
  have hscale : R * B ≤ gain R t := by dsimp [gain,B]; linarith
  calc
    _ ≤ R ^ (m+4) * B ^ (m+4) :=
      mul_le_mul_of_nonneg_left hpow (pow_nonneg hR0 _)
    _ = (R*B) ^ (m+4) := (mul_pow ..).symm
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hR0 hB) hscale _

theorem gap_one {R t : ℝ} (hR : 1 ≤ R) (ht0 : 0 ≤ t) :
    (1+R)/2 ≤ gain R t := by
  unfold gain
  linarith [mul_nonneg (sub_nonneg.mpr hR) ht0]

theorem gap_two_small {R t : ℝ} (hR0 : 1 ≤ R) (hR1 : R ≤ 3)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    R^3 * t ≤ gain R t ^ 3 := by
  let y := 1-t
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hy1 : y ≤ 1 := by dsimp [y]; linarith
  have hB : t ≤ (1-y/3)^3 := by
    dsimp [y]
    nlinarith [mul_nonneg (sq_nonneg (1-t)) (show 0 ≤ 8+t by linarith)]
  have hR : 0 ≤ R := by linarith
  have hscale : R * (1-y/3) ≤ gain R t := by
    dsimp [gain,y]
    nlinarith [mul_nonneg (sub_nonneg.mpr hR1) (sub_nonneg.mpr ht1)]
  calc
    _ ≤ R^3 * (1-y/3)^3 := mul_le_mul_of_nonneg_left hB (pow_nonneg hR _)
    _ = (R*(1-y/3))^3 := (mul_pow ..).symm
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hR (by linarith)) hscale _

theorem gap_two_interior {R t : ℝ} (hR : 1 ≤ R) (ht : 0 ≤ t) :
    27 * (R-1) * (1+R)^2 * t ≤ 32 * gain R t ^ 3 := by
  have h : 0 ≤ (1+R-2*(R-1)*t)^2 * (4*(1+R)+(R-1)*t) := by
    apply mul_nonneg (sq_nonneg _)
    linarith [mul_nonneg (sub_nonneg.mpr hR) ht]
  dsimp [gain]
  nlinarith only [h]

#print axioms large_gap
#print axioms gap_one
#print axioms gap_two_small
#print axioms gap_two_interior
end FullIntegrand
