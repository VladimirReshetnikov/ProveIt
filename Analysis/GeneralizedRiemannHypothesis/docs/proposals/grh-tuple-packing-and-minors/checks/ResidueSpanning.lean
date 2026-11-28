import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! Exact cardinality of the spanning residue tuples in the local generation argument. -/

namespace TuplePacking

open Module

private theorem columns_span_iff_independent_rows {K : Type*} [Field K] {r s : ℕ}
    (M : Matrix (Fin r) (Fin s) K) :
    Submodule.span K (Set.range M.col) = ⊤ ↔ LinearIndependent K M.row := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← M.rank_eq_finrank_span_row,
    M.rank_eq_finrank_span_cols]
  constructor
  · intro h
    rw [h, finrank_top, Module.finrank_pi]
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi, h]

/-- The number of ordered spanning s-tuples of vectors in K^r is the product
of the choices for r successively independent rows of length s. -/
theorem card_spanning_tuples (K : Type*) [Field K] [Fintype K] {r s : ℕ} (hrs : r ≤ s) :
    Nat.card {v : Fin s → Fin r → K // Submodule.span K (Set.range v) = ⊤} =
      ∏ i : Fin r, (Fintype.card K ^ s - Fintype.card K ^ i.val) := by
  let swap : {v : Fin s → Fin r → K // Submodule.span K (Set.range v) = ⊤} ≃
      {u : Fin r → Fin s → K // LinearIndependent K u} :=
    { toFun := fun v ↦ ⟨fun i j ↦ v.1 j i,
        (columns_span_iff_independent_rows (Matrix.of fun i j ↦ v.1 j i)).mp v.2⟩
      invFun := fun u ↦ ⟨fun j i ↦ u.1 i j,
        (columns_span_iff_independent_rows (Matrix.of u.1)).mpr u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr swap]
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    (card_linearIndependent (K := K) (V := Fin s → K) (k := r) (by simpa using hrs))

#print axioms card_spanning_tuples

end TuplePacking
