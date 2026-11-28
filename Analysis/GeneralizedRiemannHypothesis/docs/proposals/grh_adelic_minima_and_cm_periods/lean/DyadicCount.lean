import Mathlib.Tactic
import Mathlib.Algebra.Order.Floor.Ring

/-! Finite counting and phase selection for the adelic successive-minima estimate. -/

namespace DyadicCount

open Finset
open scoped BigOperators

/-- Upward rounding error on the logarithmic scale. -/
noncomputable def error (t : ℝ) : ℝ := (⌈t⌉ : ℤ) - t

lemma opposite_errors (t : ℝ) : error t + error (-t) ≤ 1 := by
  unfold error
  rw [Int.ceil_neg]
  push_cast
  have h : (⌈t⌉ : ℝ) ≤ (⌊t⌋ : ℝ) + 1 := by exact_mod_cast Int.ceil_le_floor_add_one t
  linarith

/-- At the phase of one of the observations, the total loss is at most
half the number of *other* observations. Ties require no special case. -/
theorem exists_phase {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → ℝ) :
    ∃ i, ∑ j, error (L i - L j) ≤ ((Fintype.card ι : ℝ) - 1) / 2 := by
  classical
  let E (i j : ι) := error (L i - L j)
  have row (i : ι) : ∑ j, (E i j + E j i) ≤ (Fintype.card ι : ℝ) - 1 := by
    rw [← sum_erase_add univ _ (mem_univ i)]
    have off : ∑ j ∈ univ.erase i, (E i j + E j i) ≤ ∑ _j ∈ univ.erase i, (1 : ℝ) := by
      apply sum_le_sum
      intro j _
      simpa [E, neg_sub] using opposite_errors (L i - L j)
    have cardpos : 0 < Fintype.card ι := Fintype.card_pos
    simpa [E, error, card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ Fintype.card ι)] using off
  have bound := sum_le_sum (s := univ) fun i _ ↦ row i
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at bound
  have swap : (∑ i, ∑ j, E j i) = ∑ i, ∑ j, E i j := sum_comm
  rw [swap] at bound
  by_contra! bad
  have strict := sum_lt_sum_of_nonempty univ_nonempty fun i _ ↦ bad i
  simp only [sum_const, card_univ, nsmul_eq_mul] at strict
  change _ < ∑ i, ∑ j, E i j at strict
  linarith

/-- Finite depth bound for a tree of occupied residue classes. The type of
class labels may change with the depth. -/
theorem occupied_card_le {α : ℕ → Type*} [∀ j, DecidableEq (α j)]
    (occupied : ∀ j, Finset (α j)) (parent : ∀ j, α (j+1) → α j)
    (bound : ℕ → ℕ) (root : (occupied 0).card ≤ 1)
    (maps : ∀ j a, a ∈ occupied (j+1) → parent j a ∈ occupied j)
    (fibres : ∀ j b, b ∈ occupied j →
      ((occupied (j+1)).filter fun a ↦ parent j a = b).card ≤ bound j)
    (J : ℕ) : (occupied J).card ≤ ∏ j ∈ range J, bound j := by
  induction J with
  | zero => simpa using root
  | succ j ih =>
    calc (occupied (j+1)).card ≤ bound j * (occupied j).card :=
          card_le_mul_card_image_of_maps_to (maps j) (bound j) (fibres j)
      _ ≤ bound j * ∏ k ∈ range j, bound k := Nat.mul_le_mul_left _ ih
      _ = ∏ k ∈ range (j+1), bound k := by rw [prod_range_succ, mul_comm]

#print axioms exists_phase
#print axioms occupied_card_le

end DyadicCount
