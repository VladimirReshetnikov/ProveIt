import Mathlib.LinearAlgebra.Pi

/-! Finite averaging on translated patches, over a field of characteristic zero.
The patch space may be infinite. The two finite families may consist of
representatives in infinite compact groups. No compatibility between the two
families is needed. -/

namespace CompactLocalization

open Finset

variable {F X K U : Type*} [Field F] [CharZero F] [Fintype K] [Fintype U] [Nonempty U]

/-- The same localization on any stable space of test functions. This
statement does not require that the functional extend to all functions on X.
The two families of maps can represent different compact subgroups. -/
theorem vanish_on_test_space {V : Type*} [AddCommGroup V] [Module F V]
    (L : V →ₗ[F] F) (pull : K → V → V) (localPull : U → V → V)
    (f : V) (w : K → V) {c : F} (hc : c ≠ 0)
    (hinv : ∀ k v, L (pull k v) = L v) (hinv' : ∀ u v, L (localPull u v) = L v)
    (partition : (∑ k : K, pull k (w k)) = c • f)
    (hzero : ∀ k, (∑ u : U, localPull u (w k)) = 0) : L f = 0 := by
  classical
  have each (k : K) : L (w k) = 0 := by
    have H := congrArg L (hzero k)
    simpa only [map_sum, map_zero, hinv', Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_eq_zero, Nat.cast_eq_zero, Fintype.card_ne_zero, false_or] using H
  have H := congrArg L partition
  simpa only [map_sum, hinv, each, Finset.sum_const_zero, map_smul, smul_eq_mul,
    zero_eq_mul, hc, false_or] using H

/-- A finite sum of translates with zero value annihilates a test function
under every invariant linear functional. -/
theorem vanish_of_translate_sum (L : (X → F) →ₗ[F] F) (h : U → X → X)
    (hinv : ∀ u (v : X → F), L (v ∘ h u) = L v) (w : X → F)
    (hzero : (∑ u : U, w ∘ h u) = 0) : L w = 0 := by
  classical
  have H := congrArg L hzero
  simpa only [map_sum, map_zero, hinv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_eq_zero, Nat.cast_eq_zero, Fintype.card_ne_zero, false_or] using H

/-- Cover the support of a function with constant positive multiplicity
by pullbacks of one mask. On each patch, pull the test function back to the
base mask before taking the local average. -/
theorem vanish_of_masked_averages (L : (X → F) →ₗ[F] F)
    (g : K → X ≃ X) (h : U → X → X) (mask f : X → F) {c : F} (hc : c ≠ 0)
    (hcover : ∀ x, f x ≠ 0 → (∑ k : K, mask (g k x)) = c)
    (hglobal : ∀ k (w : X → F), L (w ∘ g k) = L w)
    (hlocal : ∀ u (w : X → F), L (w ∘ h u) = L w)
    (hzero : ∀ k : K, (∑ u : U, (fun y ↦ mask y * f ((g k).symm y)) ∘ h u) = 0) :
    L f = 0 := by
  classical
  let w (k : K) (y : X) := mask y * f ((g k).symm y)
  have hw (k : K) : L (w k) = 0 :=
    vanish_of_translate_sum L h hlocal (w k) (hzero k)
  have hpartition : (∑ k : K, w k ∘ g k) = c • f := by
    funext x
    simp only [Finset.sum_apply, Function.comp_apply, w, Equiv.symm_apply_apply,
      Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul]
    by_cases hx : f x = 0
    · simp [hx]
    · rw [hcover x hx]
  have H := congrArg L hpartition
  simpa only [map_sum, hglobal, hw, Finset.sum_const_zero, map_smul, smul_eq_mul,
    zero_eq_mul, hc, false_or] using H

/-- When the function is invariant under the cover translates, only its
single masked local average has to be checked. -/
theorem vanish_of_one_masked_average (L : (X → F) →ₗ[F] F)
    (g : K → X ≃ X) (h : U → X → X) (mask f : X → F) {c : F} (hc : c ≠ 0)
    (hcover : ∀ x, f x ≠ 0 → (∑ k : K, mask (g k x)) = c)
    (hglobal : ∀ k (w : X → F), L (w ∘ g k) = L w)
    (hlocal : ∀ u (w : X → F), L (w ∘ h u) = L w)
    (hfixed : ∀ k y, f ((g k).symm y) = f y)
    (hzero : (∑ u : U, (fun y ↦ mask y * f y) ∘ h u) = 0) : L f = 0 := by
  apply vanish_of_masked_averages L g h mask f hc hcover hglobal hlocal
  intro k
  simpa only [hfixed] using hzero

omit [CharZero F] in
/-- A mask fixed by the averaging subgroup can be put inside the local
sum. Only vanishing on the support of the mask is needed. -/
theorem masked_translate_sum_zero {U : Type*} [Fintype U]
    (h : U → X → X) (m f : X → F) (hm : ∀ u x, m (h u x) = m x)
    (hv : ∀ x, m x ≠ 0 → (∑ u : U, f (h u x)) = 0) :
    (∑ u : U, (fun y ↦ m y * f y) ∘ h u) = 0 := by
  classical
  funext x
  simp only [Finset.sum_apply, Function.comp_apply, hm, ← Finset.mul_sum, Pi.zero_apply]
  by_cases hx : m x = 0
  · simp [hx]
  · rw [hv x hx, mul_zero]

/-- A nonempty patch on a transitive finite group orbit has constant positive
cover multiplicity. The integer counts how many translates of the base
point belong to the patch. The orbit type itself needs no finiteness instance. -/
theorem constant_patch_cover (F : Type*) [Field F] [CharZero F]
    {G Y : Type*} [Group G] [Fintype G] [MulAction G Y] (y₀ : Y)
    (trans : ∀ y : Y, ∃ a : G, a • y₀ = y)
    (patch : Y → Prop) [DecidablePred patch] (h₀ : patch y₀) :
    ∃ c : ℕ, 0 < c ∧ ∀ y : Y, (∑ a : G, if patch (a • y) then (1 : F) else 0) = c := by
  classical
  let active : Finset G := Finset.univ.filter (fun a : G ↦ patch (a • y₀))
  refine ⟨active.card, Finset.card_pos.mpr ⟨1, ?_⟩, ?_⟩
  · simpa [active] using h₀
  · rintro y
    obtain ⟨b, rfl⟩ := trans y
    calc
      (∑ a : G, if patch (a • b • y₀) then (1 : F) else 0) =
          ∑ a : G, (fun c : G ↦ if patch (c • y₀) then (1 : F) else 0) (a * b) := by
            simp only [mul_smul]
      _ = ∑ a : G, if patch (a • y₀) then (1 : F) else 0 :=
        Function.Bijective.sum_comp (Group.mulRight_bijective b) (fun c : G ↦ if patch (c • y₀) then (1 : F) else 0)
      _ = (active.card : F) := Finset.sum_boole _ _

end CompactLocalization
