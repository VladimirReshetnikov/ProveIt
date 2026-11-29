import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Content

/-! The polynomial step, in a basis adapted to the relation subspace.
Top right blocks are arbitrary and the kernel block can have dimension 0. -/
namespace SphericalChain
open Polynomial Matrix
variable {F : Type*} [Field F] [DecidableEq F]
variable {r w : Type*} [Fintype r] [Fintype w] [DecidableEq r] [DecidableEq w]

theorem exactCommonFactor (K : Matrix r r F) (U V : Matrix w w F)
    (L M : Matrix r w F) (coprime : GCDMonoid.gcd U.charpoly V.charpoly = 1) :
    let A := Matrix.fromBlocks K L 0 U
    let B := Matrix.fromBlocks K M 0 V
    GCDMonoid.gcd A.charpoly B.charpoly = K.charpoly ∧
      A.charpoly / (GCDMonoid.gcd A.charpoly B.charpoly) = U.charpoly := by
  dsimp
  rw [charpoly_fromBlocks_zero₂₁, charpoly_fromBlocks_zero₂₁,
    gcd_mul_left, coprime, mul_one, K.charpoly_monic.normalize_eq_self]
  simp [K.charpoly_monic.ne_zero]

end SphericalChain
#print axioms SphericalChain.exactCommonFactor
