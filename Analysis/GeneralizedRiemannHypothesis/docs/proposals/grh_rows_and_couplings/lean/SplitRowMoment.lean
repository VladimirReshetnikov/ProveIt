import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace SplitRowMoment
open Finset Module
open scoped Classical

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype (Module.Dual K V)]

theorem field_row_moment (W : Submodule K V) :
    (∑ a : Module.Dual K V, if a = 0 then (0 : ℚ) else
      ((Nat.card (LinearMap.range (W.dualRestrict a)) : ℚ) ^ finrank K V)⁻¹) =
      ((Fintype.card K : ℚ) ^ finrank K V - 1) / (Fintype.card K : ℚ) ^ finrank K W := by
  classical
  let q : ℚ := Fintype.card K
  let Q : ℚ := q ^ finrank K V
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := K))
  have hQ : Q ≠ 0 := pow_ne_zero _ hq
  have hrow : (Fintype.card (Module.Dual K V) : ℚ) = Q := by
    rw [Module.card_eq_pow_finrank (K := K), Subspace.dual_finrank_eq]
    push_cast
    rfl
  have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have hcard : ((univ.filter (fun a : Module.Dual K V => a ∈ W.dualAnnihilator)).card : ℚ) =
      q ^ finrank K W.dualAnnihilator := by
    rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := K)]
    push_cast
    rfl
  have hweight (a : Module.Dual K V) :
      (if a = 0 then (0 : ℚ) else
        ((Nat.card (LinearMap.range (W.dualRestrict a)) : ℚ) ^ finrank K V)⁻¹) =
      Q⁻¹ + (if a ∈ W.dualAnnihilator then 1 else 0) * (1 - Q⁻¹) -
        (if a = 0 then 1 else 0) := by
    by_cases ha : a = 0
    · subst a
      simp
    by_cases h : a ∈ W.dualAnnihilator
    · have hzero : W.dualRestrict a = 0 := h
      simp [ha, h, hzero]
    · have hn : W.dualRestrict a ≠ 0 := h
      rw [Module.Dual.range_eq_top_of_ne_zero hn, Nat.card_congr Submodule.topEquiv.toEquiv,
        Nat.card_eq_fintype_card]
      simp [ha, h, Q, q]
  simp_rw [hweight]
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_boole, hcard]
  simp only [sum_const, card_univ, nsmul_eq_mul, hrow, mul_inv_cancel₀ hQ, sum_ite_eq', mem_univ,
    ite_true]
  change 1 + q ^ finrank K W.dualAnnihilator * (1 - Q⁻¹) - 1 = (Q - 1) / q ^ finrank K W
  have hprod : q ^ finrank K W * q ^ finrank K W.dualAnnihilator = Q := by
    rw [← pow_add, hdim]
  field_simp [hQ, hq]
  linear_combination (Q - 1) * hprod

theorem product_row_moment {ι : Type*} [Fintype ι] {R : ι → Type*} [∀ i, Fintype (R i)]
    (w : ∀ i, R i → ℚ) (c : ι → ℚ) (hc : ∀ i, ∑ a, w i a = c i) :
    ∑ a : ∀ i, R i, ∏ i, w i (a i) = ∏ i, c i := by
  classical
  rw [← Fintype.prod_sum]
  simp_rw [hc]

#print axioms field_row_moment
#print axioms product_row_moment
end SplitRowMoment
