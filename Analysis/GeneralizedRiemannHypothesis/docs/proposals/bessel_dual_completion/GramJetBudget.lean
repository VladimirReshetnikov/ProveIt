import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar certificates for the real first-derivative estimate on the open Gram cell.
The arguments work in any linearly ordered field. -/
namespace GramJetBudget
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The scalar Leibniz estimate used for products of rectangular matrices. -/
theorem jet_product_bound (h a b da db : K) (hda : 0 ≤ da) (hdb : 0 ≤ db) :
    a * b + h * (a * db + da * b) ≤ (a + h * da) * (b + h * db) := by
  nlinarith only [mul_nonneg (sq_nonneg h) (mul_nonneg hda hdb)]

/-- After substituting T = 4 + s, every coefficient of each difference is nonnegative. -/
theorem gram_budget (T : K) (hT : 4 ≤ T) :
    2 + 8 * (2*T)^2 ≤ T^5 ∧
    (T^5 + 3) * (2*T) ≤ T^7 ∧
    (2*T + T^7 * T^5) * (1 + 2*T) ≤ T^14 ∧
    3 + T^7 + T^14 ≤ T^15 := by
  obtain ⟨s, hs, rfl⟩ := exists_nonneg_add_of_le hT
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [← sub_nonneg] <;> ring_nf <;> positivity

end GramJetBudget
