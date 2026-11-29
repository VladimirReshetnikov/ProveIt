import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! A mixed determinant for flag duality. All identities work over any
commutative ring. The first identity, in particular, is polynomial in both
matrix arguments and does not require invertibility. -/

namespace FlagDuality

open Matrix
variable {R a b : Type*} [CommRing R] [Fintype a] [Fintype b]
  [DecidableEq a] [DecidableEq b]

/-- Factor A out of the columns, then use a block triangular determinant. -/
theorem det_append_mul (A : Matrix (a ⊕ b) (a ⊕ b) R) (V : Matrix (a ⊕ b) b R) :
    (fromCols A.toCols₁ (A * V)).det = A.det * V.toRows₂.det := by
  let E := (1 : Matrix (a ⊕ b) (a ⊕ b) R).submatrix (Equiv.refl _) Sum.inl
  have hfirst : A * E = A.toCols₁ := mul_submatrix_one (Equiv.refl _) Sum.inl A
  have hblock : fromCols E V = fromBlocks 1 V.toRows₁ 0 V.toRows₂ := by
    ext (i | i) (j | j) <;> simp [E, one_apply]
  rw [← hfirst, ← mul_fromCols, det_mul, hblock, det_fromBlocks_zero₂₁, det_one, one_mul]

/-- For an arbitrary appended block U, the determinant divided by det(A)
is the bottom minor of the solution to A V = U. No division is performed. -/
theorem det_append (A : Matrix (a ⊕ b) (a ⊕ b) R) (hA : IsUnit A.det)
    (U : Matrix (a ⊕ b) b R) :
    (fromCols A.toCols₁ U).det = A.det * (A⁻¹ * U).toRows₂.det := by
  simpa only [A.mul_nonsing_inv_cancel_left U hA] using det_append_mul A (A⁻¹ * U)

/-- Taking arbitrary coordinate columns gives the signed complementary flag
minor without testing, sorting or complementing the chosen rows. Repeated
rows are allowed. The order on b is shared by the two determinants. -/
theorem det_append_coordinate_columns (A : Matrix (a ⊕ b) (a ⊕ b) R)
    (hA : IsUnit A.det) (rows : b → a ⊕ b) :
    (fromCols A.toCols₁ ((1 : Matrix (a ⊕ b) (a ⊕ b) R).submatrix
      (Equiv.refl _) rows)).det =
      A.det * (A⁻¹.transpose.submatrix rows Sum.inr).det := by
  rw [det_append A hA, mul_submatrix_one]
  congr 1
  exact (det_transpose _).symm

/-- Reordering appended columns has the same determinant effect as
reordering the bottom rows. Take π = Fin.revPerm for the reversed frame. -/
theorem det_append_reordered (A : Matrix (a ⊕ b) (a ⊕ b) R)
    (hA : IsUnit A.det) (U : Matrix (a ⊕ b) b R) (π : Equiv.Perm b) :
    (fromCols A.toCols₁ (U.submatrix id π)).det =
      A.det * ((A⁻¹ * U).toRows₂.submatrix π id).det := by
  rw [det_append A hA]
  change A.det * ((A⁻¹ * U).toRows₂.submatrix id π).det = _
  rw [det_permute', det_permute]

/-- The mixed determinant for two arbitrary flags. The injection selecting the
columns of H may be the first b positions in its own frame. Reordering these
columns simultaneously implements the same ordering on the last rows of A⁻¹ H. -/
theorem det_two_flags (A H : Matrix (a ⊕ b) (a ⊕ b) R)
    (hA : IsUnit A.det) (cols : b → a ⊕ b) (π : Equiv.Perm b) :
    (fromCols A.toCols₁ (H.submatrix id (cols ∘ π))).det =
      A.det * ((A⁻¹ * H).submatrix (Sum.inr ∘ π) cols).det :=
  det_append_reordered A hA (H.submatrix id cols) π

/-- A reversal on the appended coordinate columns matches reversal on the
column index of the inverse-transpose flag. They contribute the same sign. -/
theorem det_append_coordinate_reordered (A : Matrix (a ⊕ b) (a ⊕ b) R)
    (hA : IsUnit A.det) (rows : b → a ⊕ b) (π : Equiv.Perm b) :
    (fromCols A.toCols₁ ((1 : Matrix (a ⊕ b) (a ⊕ b) R).submatrix
      (Equiv.refl _) (rows ∘ π))).det =
      A.det * (A⁻¹.transpose.submatrix rows (Sum.inr ∘ π)).det := by
  rw [det_append_coordinate_columns A hA]
  let F := A⁻¹.transpose.submatrix rows Sum.inr
  change A.det * (F.submatrix π id).det = A.det * (F.submatrix id π).det
  rw [det_permute, det_permute']

/-- Principal Jacobi identity, with the complement in any common ordering π.
This version includes zero-size blocks without hypotheses on the rank. -/
theorem det_complement_principal (A : Matrix (a ⊕ b) (a ⊕ b) R)
    (hA : IsUnit A.det) (π : Equiv.Perm b) :
    A.toBlocks₁₁.det =
      A.det * (A⁻¹.transpose.submatrix (Sum.inr ∘ π) (Sum.inr ∘ π)).det := by
  let E := (1 : Matrix (a ⊕ b) (a ⊕ b) R).submatrix (Equiv.refl _) Sum.inr
  have hblock : fromCols A.toCols₁ E = fromBlocks A.toBlocks₁₁ 0 A.toBlocks₂₁ 1 := by
    ext (i | i) (j | j) <;> simp [E, one_apply, toBlocks₁₁, toBlocks₂₁]
  have h := det_append_coordinate_columns A hA Sum.inr
  change (fromCols A.toCols₁ E).det = _ at h
  rw [hblock, det_fromBlocks_zero₁₂, det_one, mul_one] at h
  change A.toBlocks₁₁.det = A.det *
    ((A⁻¹.transpose.submatrix Sum.inr Sum.inr).submatrix π π).det
  rwa [det_submatrix_equiv_self]

/-- Transfer the principal-complement identity to an arbitrary row enumeration.
Using the same reversal on both selected indices avoids any orientation factor. -/
theorem det_complement_of_frame {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (hA : IsUnit A.det) (frame : a ⊕ b ≃ n)
    (π : Equiv.Perm b) :
    (A.submatrix (frame ∘ Sum.inl) (frame ∘ Sum.inl)).det =
      A.det * (A⁻¹.transpose.submatrix
        (frame ∘ Sum.inr ∘ π) (frame ∘ Sum.inr ∘ π)).det := by
  have h := det_complement_principal (A.submatrix frame frame)
    (by simpa using hA) π
  rw [det_submatrix_equiv_self, inv_submatrix_equiv] at h
  exact h

end FlagDuality

#print axioms FlagDuality.det_append_mul
#print axioms FlagDuality.det_append
#print axioms FlagDuality.det_append_coordinate_columns
#print axioms FlagDuality.det_append_reordered
#print axioms FlagDuality.det_two_flags
#print axioms FlagDuality.det_append_coordinate_reordered
#print axioms FlagDuality.det_complement_principal

#print axioms FlagDuality.det_complement_of_frame
