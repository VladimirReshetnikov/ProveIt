import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The block identity for the restriction of the proposed twisting polynomial.
The coefficient ring can be a polynomial ring, and the diagonal block can be singular. -/

namespace SelmerBorder

open Matrix

variable {R k d : Type*} [CommRing R]

theorem det_on_line [Fintype k] [DecidableEq k] [Fintype d] [DecidableEq d] (F : Matrix k k R) (H : Matrix k d R)
    (D : Matrix d d R) (T : Matrix d k R) :
    (fromBlocks F H (D * T) (-D)).det = (F + H * T).det * (-D).det := by
  have shear :
      (fromBlocks (1 : Matrix k k R) (0 : Matrix k d R) T (1 : Matrix d d R)).det = 1 := by
    rw [det_fromBlocks_zero₁₂, det_one, det_one, one_mul]
  calc
    _ = (fromBlocks F H (D * T) (-D) *
        fromBlocks (1 : Matrix k k R) (0 : Matrix k d R) T (1 : Matrix d d R)).det := by
          rw [det_mul, shear, mul_one]
    _ = _ := by
          simp [fromBlocks_multiply, det_fromBlocks_zero₂₁]

/-- The specialization used for actual character values, over the quotient coefficient ring. -/
theorem zeroExtension_mem [Fintype k] [Fintype d] (F : Matrix k k R) (H : Matrix k d R)
    (V : Matrix d k R) (D : Matrix d d R) (z : k → R)
    (hF : F *ᵥ z = 0) (hV : V *ᵥ z = 0) :
    (fromBlocks F H V (-D)) *ᵥ (Sum.elim z (0 : d → R)) = 0 := by
  rw [fromBlocks_mulVec]
  change Sum.elim (F *ᵥ z + H *ᵥ 0) (V *ᵥ z + (-D) *ᵥ 0) = 0
  funext i
  cases i <;> simp [hF, hV]

theorem zeroExtension_injective :
    Function.Injective (fun z : k → R => Sum.elim z (0 : d → R)) := by
  intro z z' h
  exact funext fun i => congrFun h (Sum.inl i)

end SelmerBorder

#print axioms SelmerBorder.det_on_line

#print axioms SelmerBorder.zeroExtension_mem
#print axioms SelmerBorder.zeroExtension_injective
