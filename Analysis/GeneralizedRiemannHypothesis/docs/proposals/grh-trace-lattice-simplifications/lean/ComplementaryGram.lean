import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! In an integer basis adapted to a primitive sublattice, the lower-right block
of the inverse Gram matrix is the Gram matrix of its trace-dual annihilator.
This file checks the complementary determinant identity used in the proof. -/

namespace TraceLattice

open Matrix

variable {K m n : Type*} [CommRing K] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

theorem complementaryGramDet (A : Matrix m m K) (B : Matrix m n K)
    (C : Matrix n m K) (D : Matrix n n K)
    [Invertible A] [Invertible (fromBlocks A B C D)] :
    (fromBlocks A B C D).det *
      ((⅟(fromBlocks A B C D)).submatrix Sum.inr Sum.inr).det = A.det := by
  let := invertibleOfFromBlocks₁₁Invertible A B C D
  have cancel : (D - C * ⅟A * B).det * (⅟(D - C * ⅟A * B)).det = 1 := by
    rw [← Matrix.det_mul, mul_invOf_self, Matrix.det_one]
  rw [invOf_fromBlocks₁₁_eq, det_fromBlocks₁₁]
  change A.det * (D - C * ⅟A * B).det * (⅟(D - C * ⅟A * B)).det = _
  rw [mul_assoc, cancel, mul_one]

#print axioms complementaryGramDet
end TraceLattice
