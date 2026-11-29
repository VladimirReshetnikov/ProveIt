import Mathlib.Algebra.BigOperators.Intervals

/-! Multiply the principal complementary-minor equation over all proper
column heights. Height zero has no determinant factor, for every rank. -/

namespace FlagDuality
open Finset

theorem weight_reflection {S : Type*} [CommMonoid S] (n : ℕ)
    (κ κ' : ℕ → ℕ) (L T : ℕ → S) (D : S)
    (hκ : ∀ h ∈ Ico 1 n, κ' h = κ (n - h))
    (hJacobi : ∀ h ∈ Ico 1 n, D * T h = L (n - h)) :
    D ^ (∑ h ∈ Ico 1 n, κ h) * (∏ h ∈ Ico 1 n, T h ^ κ h) =
      ∏ h ∈ Ico 1 n, L h ^ κ' h := by
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  calc
    _ = ∏ h ∈ Ico 1 n, (fun j ↦ L j ^ κ' j) (n - h) := by
      apply prod_congr rfl
      intro h hh
      obtain ⟨hpos, hlt⟩ := mem_Ico.mp hh
      have hrev : n - h ∈ Ico 1 n := mem_Ico.mpr ⟨by omega, by omega⟩
      simp only [← mul_pow, hJacobi h hh, hκ _ hrev, Nat.sub_sub_self hlt.le]
    _ = _ := by simpa using prod_Ico_reflect (fun j ↦ L j ^ κ' j) 1 (m := n) (n := n) (by omega)

end FlagDuality

#print axioms FlagDuality.weight_reflection
