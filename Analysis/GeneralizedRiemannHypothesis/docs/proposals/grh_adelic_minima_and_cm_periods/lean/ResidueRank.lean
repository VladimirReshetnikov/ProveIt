import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.RingTheory.Localization.Module
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Residue labels in a lattice branch according to the dimension of their rational span. -/

namespace ResidueRank

open Module

/-- A family pairwise distinct modulo n in a finite free integer module has
at most n^rank members. We allow any positive modulus. -/
theorem card_le_pow_finrank {I M : Type*} [Fintype I] [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] (n : ℕ) [NeZero n] (f : I → M)
    (separate : ∀ i j, (∃ z : M, f i - f j = n • z) → i = j) :
    Fintype.card I ≤ n ^ finrank ℤ M := by
  classical
  let b := (Module.finBasis ℤ M).equivFun
  let digits (i : I) (t : Fin (finrank ℤ M)) : ZMod n := b (f i) t
  have inj : Function.Injective digits := by
    intro i j h
    apply separate i j
    have eqmod (t : Fin (finrank ℤ M)) : ((b (f j) t : ℤ) : ZMod n) = (b (f i) t : ℤ) :=
      (congrFun h t).symm
    have dvd (t : Fin (finrank ℤ M)) : (n : ℤ) ∣ b (f i) t - b (f j) t :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp (eqmod t)
    choose w hw using dvd
    refine ⟨b.symm w, b.injective ?_⟩
    ext t
    simpa [nsmul_eq_mul] using hw t
  simpa using Fintype.card_le_of_injective digits inj

/-- Restrict to the finitely generated subgroup spanned by the labels.
No finite generation of the ambient subgroup L is required. -/
theorem card_le_pow_rational_span {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℚ V]
    (L : AddSubgroup V) (n : ℕ) [NeZero n] (f : I → V) (mem : ∀ i, f i ∈ L)
    (separate : ∀ i j, (∃ z ∈ L, f i - f j = n • z) → i = j) :
    Fintype.card I ≤ n ^ finrank ℚ (Submodule.span ℚ (Set.range f)) := by
  classical
  let S := Submodule.span ℤ (Set.range f)
  have : Module.IsTorsionFree ℤ V := .trans_faithfulSMul ℤ ℚ V
  have : Module.Finite ℤ S := Module.Finite.span_of_finite ℤ (Set.finite_range f)
  have inc : S ≤ L.toIntSubmodule := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact mem i)
  let f' (i : I) : S := ⟨f i, Submodule.subset_span (Set.mem_range_self i)⟩
  have bound := card_le_pow_finrank n f' (fun i j h ↦ by
    obtain ⟨z, hz⟩ := h
    exact separate i j ⟨z, inc z.property, congrArg Subtype.val hz⟩)
  let T := Submodule.span ℚ (Set.range f)
  have : Module.Finite ℚ T := Module.Finite.span_of_finite ℚ (Set.finite_range f)
  have embed : S ≤ T.restrictScalars ℤ := Submodule.span_le.mpr Submodule.subset_span
  let e : S →ₗ[ℤ] T := Submodule.inclusion embed
  have hi := (Module.finBasis ℤ S).linearIndependent.map' e
    (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective embed))
  have hq := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hi
  have rank_le : finrank ℤ S ≤ finrank ℚ T := by
    simpa using hq.fintype_card_le_finrank
  exact bound.trans (Nat.pow_le_pow_right (NeZero.pos n) rank_le)

/-- Over a finite extension of ℚ the branching exponent is at most
the extension degree times the dimension of the span over the extension. -/
theorem card_le_pow_extension_span {I K V : Type*} [Fintype I] [Field K]
    [Algebra ℚ K] [Module.Finite ℚ K] [AddCommGroup V] [Module K V]
    [Module ℚ V] [IsScalarTower ℚ K V] (L : AddSubgroup V) (n : ℕ) [NeZero n]
    (f : I → V) (mem : ∀ i, f i ∈ L)
    (separate : ∀ i j, (∃ z ∈ L, f i - f j = n • z) → i = j) :
    Fintype.card I ≤ n ^ (finrank ℚ K * finrank K (Submodule.span K (Set.range f))) := by
  let T := Submodule.span K (Set.range f)
  have : Module.Finite K T := Module.Finite.span_of_finite K (Set.finite_range f)
  have : Module.Finite ℚ T := Module.Finite.trans K T
  have embed : Submodule.span ℚ (Set.range f) ≤ T.restrictScalars ℚ :=
    Submodule.span_le.mpr Submodule.subset_span
  have inj := Submodule.inclusion_injective embed
  have rle : finrank ℚ (Submodule.span ℚ (Set.range f)) ≤ finrank ℚ T :=
    LinearMap.finrank_le_finrank_of_injective inj
  rw [← Module.finrank_mul_finrank ℚ K T] at rle
  exact (card_le_pow_rational_span L n f mem separate).trans
    (Nat.pow_le_pow_right (NeZero.pos n) rle)

/-- In one class modulo dL, assume the normalized differences from b lie
in the finite-dimensional subspace W. Distinct children modulo 2dL are
then bounded by the rational dimension of W, expressed over K. -/
theorem dyadic_children {I K V : Type*} [Fintype I] [Field K] [Algebra ℚ K]
    [Module.Finite ℚ K] [AddCommGroup V] [Module K V] [Module ℚ V]
    [IsScalarTower ℚ K V] (L : AddSubgroup V) (W : Submodule K V)
    [Module.Finite K W] (b : V) (d : ℕ) (p : I → V)
    (same_parent : ∀ i, ∃ w ∈ L, w ∈ W ∧ p i = b + d • w)
    (distinct_children : ∀ i j, (∃ z ∈ L, p i - p j = (d * 2) • z) → i = j) :
    Fintype.card I ≤ 2 ^ (finrank ℚ K * finrank K W) := by
  classical
  choose w hwL hwW hwp using same_parent
  have separate (i j : I) (h : ∃ z ∈ L, w i - w j = 2 • z) : i = j := by
    obtain ⟨z, hz, heq⟩ := h
    apply distinct_children i j
    exact ⟨z, hz, by rw [hwp i, hwp j, add_sub_add_left_eq_sub, ← smul_sub, heq, smul_smul]⟩
  have bound := card_le_pow_extension_span (K := K) L 2 w hwL separate
  have inc : Submodule.span K (Set.range w) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hwW i
  exact bound.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Submodule.finrank_mono inc)))

#print axioms card_le_pow_finrank
#print axioms card_le_pow_rational_span
#print axioms card_le_pow_extension_span
#print axioms dyadic_children

end ResidueRank
