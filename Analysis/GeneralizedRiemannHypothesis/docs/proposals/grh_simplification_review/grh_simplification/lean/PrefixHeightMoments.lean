import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic

/-!
# A product of height moments for injectively encoded finite families

This file checks the finite-sum core of the proposed GlobalSieve refactor.
It does not import GRH, and it does not claim to verify its adelic adapter.
-/

open scoped BigOperators
open Finset

namespace PrefixHeightMoments

/-- An injectively encoded family is bounded by the product of coordinate moment bounds.
The encoding may be by prefix products, so its image need not be a Cartesian product. -/
theorem sum_le_product_of_moments {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (p : κ → ι → α) (hp : Function.Injective p)
    (h : α → ℝ) (hh : ∀ a, 0 ≤ h a)
    (C : ℝ) (_hC : 0 ≤ C) (hSum : ∀ B : Finset α, ∑ a ∈ B, h a ≤ C)
    (K : ι → ℝ) (hK : ∀ j, 0 ≤ K j) (w : κ → ℝ)
    (hw : ∀ x, w x ≤ ∏ j, K j * h (p x j)) :
    ∑ x, w x ≤ C ^ Fintype.card ι * ∏ j, K j := by
  classical
  let B : ι → Finset α := fun j ↦ univ.image fun x : κ ↦ p x j
  have hImage : univ.image p ⊆ Fintype.piFinset B := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    simp [B]
  calc
    ∑ x, w x ≤ ∑ y ∈ Fintype.piFinset B, ∏ j, K j * h (y j) :=
      sum_le_sum_of_injOn p hp.injOn hImage (fun x _ ↦ hw x)
        (fun y _ _ ↦ prod_nonneg fun j _ ↦ mul_nonneg (hK j) (hh (y j)))
    _ = ∏ j, ∑ a ∈ B j, K j * h a := (prod_univ_sum B (fun j a ↦ K j * h a)).symm
    _ = ∏ j, K j * ∑ a ∈ B j, h a := by simp only [mul_sum]
    _ ≤ ∏ j, K j * C := prod_le_prod₀
      (fun j _ ↦ mul_nonneg (hK j) (sum_nonneg fun a _ ↦ hh a))
      (fun j _ ↦ mul_le_mul_of_nonneg_left (hSum (B j)) (hK j))
    _ = C ^ Fintype.card ι * ∏ j, K j := by
      rw [prod_mul_distrib, prod_const, card_univ, mul_comm]

/-- Multiplying by the cube of a positive height exposes a summable majorant. -/
theorem le_inverse_cube_of_mul_cube_le {w H K : ℝ} (hH : 0 < H)
    (hw : w * H ^ 3 ≤ K) : w ≤ K * (H⁻¹) ^ 3 := by
  rw [inv_pow, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hH 3)).mpr hw

/-- A uniform coordinate constant is raised only to the number of encoded coordinates. -/
theorem sum_le_uniform_moment {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (p : κ → ι → α) (hp : Function.Injective p)
    (h : α → ℝ) (hh : ∀ a, 0 ≤ h a)
    (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hSum : ∀ B : Finset α, ∑ a ∈ B, h a ≤ C)
    (w : κ → ℝ) (hw : ∀ x, w x ≤ ∏ j, K * h (p x j)) :
    ∑ x, w x ≤ (C * K) ^ Fintype.card ι := by
  simpa only [prod_const, card_univ, mul_pow] using
    sum_le_product_of_moments p hp h hh C hC hSum (fun _ ↦ K) (fun _ ↦ hK) w hw

#print axioms sum_le_product_of_moments
#print axioms le_inverse_cube_of_mul_cube_le
#print axioms sum_le_uniform_moment

end PrefixHeightMoments
