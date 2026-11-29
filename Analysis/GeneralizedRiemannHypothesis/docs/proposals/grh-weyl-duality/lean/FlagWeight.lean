import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-! The integral polynomial used in a row of the duality matrix has the
correct flag weight, including on singular frames and over arbitrary coefficient rings. -/

namespace FlagWeight

open Matrix
variable {R a b : Type*} [CommRing R] [Fintype a] [Fintype b]
  [DecidableEq a] [DecidableEq b]

/-- Changing the variable columns on the right gives exactly one determinant
of the change. Fixed columns can be arbitrary and need no ordering property. -/
theorem mixed_weight (Z : Matrix (a ⊕ b) a R) (U : Matrix (a ⊕ b) b R)
    (H : Matrix a a R) :
    (fromCols (Z * H) U).det = (fromCols Z U).det * H.det := by
  have hm : fromCols Z U * fromBlocks H 0 0 1 = fromCols (Z * H) U := by
    simp [fromCols_mul_fromBlocks]
  rw [← hm, det_mul, det_fromBlocks_zero₂₁, det_one, mul_one]

omit [DecidableEq a] [DecidableEq b] in
/-- For an upper block triangular action on the full frame the first columns
see only the upper left block. This is the action in the definition of nabla. -/
theorem first_columns (Z : Matrix (a ⊕ b) a R) (T : Matrix (a ⊕ b) b R)
    (H : Matrix a a R) (B : Matrix a b R) (C : Matrix b b R) :
    (fromCols Z T * fromBlocks H B 0 C).toCols₁ = Z * H := by
  simp [fromCols_mul_fromBlocks]

/-- One column factor under the array action used by the readable proof.
The fixed block is arbitrary. The summation uses natural column numbers. -/
theorem mixed_weight_array {s : ℕ} {u : Type*} [Fintype u] [DecidableEq u]
    (y : (Fin s ⊕ u) × ℕ → R) (β : ℕ → ℕ → R) (U : Matrix (Fin s ⊕ u) u R) :
    (fromCols (Matrix.of fun r (j : Fin s) ↦
        ∑ i ∈ Finset.range (j.val + 1), y (r, i) * β i j.val) U).det =
      (fromCols (Matrix.of fun r (j : Fin s) ↦ y (r, j.val)) U).det *
        ∏ i : Fin s, β i.val i.val := by
  let H : Matrix (Fin s) (Fin s) R := of fun i j ↦ if i ≤ j then β i.val j.val else 0
  let Z : Matrix (Fin s ⊕ u) (Fin s) R := of fun r j ↦ y (r, j.val)
  have hcols : (of fun r (j : Fin s) ↦
      ∑ i ∈ Finset.range (j.val + 1), y (r, i) * β i j.val) = Z * H := by
    ext r j
    simp [Z, H, Finset.sum_ite, Finset.filter_ge_eq_Iic, Nat.range_succ_eq_Iic,
      ← Fin.map_valEmbedding_Iic, Matrix.mul_apply]
  have htri : H.IsUpperTriangular := fun i j hlt ↦ ite_eq_right hlt.not_ge
  rw [hcols, mixed_weight, det_of_isUpperTriangular htri]
  simp [Z, H]

end FlagWeight

#print axioms FlagWeight.mixed_weight
#print axioms FlagWeight.first_columns
#print axioms FlagWeight.mixed_weight_array
