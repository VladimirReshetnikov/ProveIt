import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Independent lemmas for the finite Bessel character calculation. -/
namespace KrylovMoments
open Finset

/-- Vanishing early moments and a nonzero last moment force the
first d+1 iterates to be linearly independent over the field. -/
theorem independent_of_moments {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : Module.End K V) (v : V) (l : V →ₗ[K] K) (d : ℕ)
    (small : ∀ j < d, l ((A ^ j) v) = 0) (last : l ((A ^ d) v) ≠ 0) :
    LinearIndependent K (fun i : Fin (d+1) ↦ (A ^ (i : ℕ)) v) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c relation
  by_contra! bad
  let support := univ.filter (fun i : Fin (d+1) ↦ c i ≠ 0)
  have nonempty : support.Nonempty := by
    obtain ⟨i, hi⟩ := bad
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let i := support.max' nonempty
  have ci : c i ≠ 0 := (mem_filter.mp (support.max'_mem nonempty)).2
  let functional := l.comp (A ^ (d - (i : ℕ)))
  have test := congrArg functional relation
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at test
  have evaluate (j : Fin (d+1)) :
      functional ((A ^ (j : ℕ)) v) = l ((A ^ (d - (i : ℕ) + j)) v) := by
    rw [pow_add]
    rfl
  rw [sum_eq_single i] at test
  · rw [evaluate] at test
    have id_index : d - (i : ℕ) + i = d := by omega
    exact (mul_ne_zero ci last) (by simpa only [id_index] using test)
  · intro j _ ne
    by_cases cj : c j = 0
    · simp [cj]
    · have hji : j ≤ i := support.le_max' _ (mem_filter.mpr ⟨mem_univ _, cj⟩)
      have lt : (j : ℕ) < i := Fin.lt_def.mp (lt_of_le_of_ne hji ne)
      rw [evaluate, small _ (by omega), mul_zero]
  · simp

/-- An independent list with prescribed linear images leaves exactly one
independent choice for each complementary basis vector. -/
noncomputable def extensionsEquiv {K V W I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {v : I → V} (hv : LinearIndependent K v) (w : I → W) :
    {f : V →ₗ[K] W // ∀ i, f (v i) = w i} ≃ (Module.Basis.sumExtendIndex hv → W) := by
  classical
  let b := Module.Basis.sumExtend hv
  have left (i : I) : b (Sum.inl i) = v i := by
    simp only [b, Module.Basis.sumExtend, Module.Basis.reindex_apply,
      Module.Basis.extend_apply_self]
    rfl
  refine
    { toFun := fun f j ↦ f.1 (b (.inr j))
      invFun := fun u ↦ ⟨b.constr K (Sum.elim w u), fun i ↦ ?_⟩
      left_inv := fun f ↦ ?_
      right_inv := fun u ↦ ?_ }
  · rw [← left i, b.constr_basis]
    rfl
  · apply Subtype.ext
    apply b.ext
    intro i
    rw [b.constr_basis]
    cases i with
    | inl i => simpa only [left, Sum.elim_inl] using (f.2 i).symm
    | inr j => rfl
  · funext j
    exact b.constr_basis _ _ _

/-- In dimension r, specifying d independent inputs leaves |W|^(r−d) maps. -/
theorem card_extensions {K V W I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [AddCommGroup W] [Module K W] [Finite W] [Finite I]
    {v : I → V} (hv : LinearIndependent K v) (w : I → W) :
    Nat.card {f : V →ₗ[K] W // ∀ i, f (v i) = w i}
      = Nat.card W ^ (Module.finrank K V - Nat.card I) := by
  classical
  let := Fintype.ofFinite I
  let b := Module.Basis.sumExtend hv
  have := Module.Finite.finite_basis b
  have : Finite (Module.Basis.sumExtendIndex hv) :=
    Finite.of_injective (Sum.inr (α := I)) Sum.inr_injective
  have : Fintype (Module.Basis.sumExtendIndex hv) := Fintype.ofFinite _
  have sizes := Module.finrank_eq_card_basis b
  rw [Fintype.card_sum] at sizes
  rw [Nat.card_congr (extensionsEquiv hv w), Nat.card_fun]
  simp only [Nat.card_eq_fintype_card]
  congr 1
  omega

/-- The normalized second moment is bounded by the reciprocal success fraction.
Here the two hypotheses record the sum and the pointwise maximum of the counts. -/
theorem normalized_square_bound {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {I : Type*} [Fintype I] (count : I → R)
    {maximum mean : R} (positive : 0 < mean) (nonneg : ∀ i, 0 ≤ count i)
    (bounded : ∀ i, count i ≤ maximum)
    (total : ∑ i, count i = Fintype.card I * mean) :
    (∑ i, (count i / mean) ^ 2) ≤ (Fintype.card I : R) * (maximum / mean) := by
  have hs : ∑ i, (count i) ^ 2 ≤ maximum * ∑ i, count i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ ↦ by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (bounded i) (nonneg i)
  simp_rw [div_pow]
  rw [← sum_div, div_le_iff₀ (sq_pos_of_pos positive)]
  rw [total] at hs
  exact hs.trans_eq (by field_simp)
end KrylovMoments
