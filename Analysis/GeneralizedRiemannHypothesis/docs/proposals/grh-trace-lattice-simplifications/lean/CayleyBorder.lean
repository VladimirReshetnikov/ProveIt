import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Abel

/-! Determinant factor for the compact unitary Cayley-coordinate recurrence. -/

namespace CayleyBorder

open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem border_add_product {R : Type*} [CommRing R] (P : Matrix ι ι R)
    (B : Matrix ι κ R) (C : Matrix κ ι R) (D : Matrix κ κ R) :
    (fromBlocks P (P * B) C (D + C * B)).det = P.det * D.det := by
  have h : fromBlocks P (P * B) C (D + C * B) =
      fromBlocks P 0 C D * fromBlocks 1 B 0 1 := by
    simp [fromBlocks_multiply, add_comm]
  rw [h, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁]
  simp

/-- Applied with a one-column Z, Hermitian A, and real scalar U, this
    computes the determinant at the transformed last column and corner.
    The algebra holds for general block sizes and needs no inverse. -/
theorem cayley_border {R : Type*} [CommRing R] (i : R) (hi : i * i = -1)
    (A : Matrix ι ι R) (Z : Matrix ι κ R) (Zs : Matrix κ ι R) (U : Matrix κ κ R) :
    (fromBlocks (1 + i • A) ((1 + i • A) * (i • Z))
      (i • (Zs * (1 - i • A)))
      (1 + i • (Zs * A * Z + (1 + Zs * Z) * U))).det =
    (1 + i • A).det * ((1 + Zs * Z) * (1 + i • U)).det := by
  refine Eq.trans ?_ (border_add_product _ (i • Z) (i • (Zs * (1 - i • A))) _)
  congr 2
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, smul_smul,
    hi, neg_one_smul, Matrix.neg_mul, smul_neg, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

#print axioms cayley_border
end CayleyBorder
