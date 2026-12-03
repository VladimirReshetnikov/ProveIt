import Lib.General.Algebra.SharpMinors

/-!
# Finite evaluated rows of a system of linear equations

An unlimited family of equations over a finite coefficient ring
has only finitely many different rows. The system consisting of
those rows has the identical kernel over any module.
-/

noncomputable section

namespace New.Selmer

open Matrix

set_option autoImplicit false
set_option maxHeartbeats 360000

variable {r k Q B : Type*} [CommRing Q] [Fintype k]

/-- Keep exactly the evaluated rows of the original relation matrix,
including all rows that arise before reduction. -/
def finiteReducedRows (A : Matrix r k Q) : Set (k → Q) :=
  Set.range fun i ↦ A i

/-- Each distinct original row appears once after evaluating the
coefficients in the finite quotient. -/
def finiteReducedRowMatrix (A : Matrix r k Q) : Matrix (finiteReducedRows A) k Q :=
  fun i j ↦ i.val j

theorem matrixKernel_finiteReducedRowMatrix (A : Matrix r k Q)
    [AddCommGroup B] [Module Q B] :
    matrixKernel (finiteReducedRowMatrix A) B = matrixKernel A B := by
  ext w
  rw [mem_matrixKernel, mem_matrixKernel]
  constructor
  · intro h i
    exact h ⟨A i, ⟨i, rfl⟩⟩
  · intro h i
    obtain ⟨j, eq⟩ := i.prop
    change ∑ l : k, i.val l • w l = 0
    rw [← eq]
    exact h j

omit [CommRing Q] in
/-- The row indices are finite and bounded by the number of
coefficient vectors of the original column width. -/
theorem card_finiteReducedRows_le (A : Matrix r k Q) [Finite Q] :
    Nat.card (finiteReducedRows A) ≤ Nat.card Q ^ Fintype.card k := by
  have bound := Nat.card_le_card_of_injective
    (fun x : finiteReducedRows A ↦ (x : k → Q)) Subtype.val_injective
  simpa only [Nat.card_fun, Nat.card_eq_fintype_card (α := k)] using bound

/-- When the module is the quotient coefficient ring itself, mapping
the coefficients and selecting the distinct rows preserves the
kernel over the original scalars. -/
theorem matrixKernel_finiteReducedRowMatrix_map {O : Type*} [CommRing O] [Algebra O Q]
    (A : Matrix r k O) :
    matrixKernel A Q =
      (matrixKernel (finiteReducedRowMatrix (A.map (algebraMap O Q))) Q).restrictScalars O := by
  rw [matrixKernel_finiteReducedRowMatrix]
  ext w
  rw [Submodule.restrictScalars_mem, mem_matrixKernel, mem_matrixKernel]
  simp only [Algebra.smul_def, Matrix.map_apply, Algebra.algebraMap_self_apply]

end New.Selmer

end
