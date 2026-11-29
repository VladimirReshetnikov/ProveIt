import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Ring
open MeasureTheory ENNReal
open scoped ENNReal
noncomputable section
namespace AdapterChecks
/-! Isolated source-shaped tests for the glue of the proposed local estimate.
The actual project consumers still require an integrated build. -/

theorem reserve {j : ℕ} {r v : ℕ} (hn : 0 < j) (hr : 9 * 10^7*j^4 + r ≤ v) :
    r + (400*j^2)*(50000*j^2 + 9*j) ≤ v := by
  have := Nat.pow_le_pow_right hn (show 3 ≤ 4 by decide)
  grind

theorem oneFrameFactors {L V t A B C H : ℝ≥0∞} {v n : ℕ} :
   V*t^v*A*B*L^(1500000*n^3)*(L*H^2)^(25000*n^2)*C*L =
   V*(A*B*C)*L^(1500000*n^3+25000*n^2+1)*t^v*H^(50000*n^2) := by ring

theorem dyadicWeightSum {n : ℕ} (hn : 0 < n) :
    ∑' i : ℕ, ((2 : ℝ≥0∞) ^ i)⁻¹ ^ (9 * n) ≤ 2 := by
    calc _ ≤ ∑' i : ℕ, ((2 : ℝ≥0∞) ^ i)⁻¹ := by
           apply ENNReal.tsum_le_tsum
           intro i
           have hinv : ((2 : ℝ≥0∞) ^ i)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (one_le_pow₀ one_le_two)
           simpa using pow_le_pow_right_of_le_one' hinv (show 1 ≤ 9 * n by lia)
         _ ≤ 2 := by simp [ENNReal.inv_pow, ENNReal.tsum_geometric]

theorem idealWeightSum {J : Type} {h : J → ℕ} (hnon : ∀ j, h j ≠ 0) {n m : ℕ} (hm : m < 9*n)
    (hz : ∑' j, (h j : ℝ≥0∞)⁻¹ ^ m ≤ 2) : ∑' j, (h j : ℝ≥0∞)⁻¹ ^ (9*n) ≤ 2 := by
  apply le_trans (b := ∑' j, (h j : ℝ≥0∞)⁻¹ ^ m) _ hz
  apply ENNReal.tsum_le_tsum
  intro j
  apply pow_le_pow_right_of_le_one' _ hm.le
  exact ENNReal.inv_le_one.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (hnon j))

#print axioms reserve
#print axioms oneFrameFactors
#print axioms dyadicWeightSum
#print axioms idealWeightSum
end AdapterChecks
