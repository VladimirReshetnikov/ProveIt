import New.Determinant.Chain.GluedLiftNormalizationPhase

/-!
# Magnitude of a vacuum rescaling on a completed target family

The rank-one multiplier accumulates with the sum of the edge ranks.
If it changes the common scalar of the short columns, the completed
Gram determinant sees exactly the corresponding power of its marked
absolute value, with the auxiliary columns held fixed.
-/

noncomputable section

namespace New

open Finset Matrix
open scoped BigOperators

namespace Data

variable {P : Parameters} (D : Data P)

/-- The sum of the rank-one vacuum exponents in the source upper chain. -/
def upperVacuumExponent : ℕ := ∑ j ∈ range D.m, Fintype.card (D.X (j+1) × D.X j)

/-- The source upper-chain scale with only the vacuum changed. -/
theorem upperChainPhase_one_eq_pow (v : ℂ) :
    D.upperChainPhase 1 v = v ^ D.upperVacuumExponent := by
  simp only [upperChainPhase, upperVacuumExponent, one_pow, one_mul, Finset.prod_pow_eq_pow_sum]

end Data

private theorem gram_eq_of_values {I J : Type} [Fintype I]
    (G : Matrix I I ℂ) (v : J → I → ℂ) :
    formGram G v = (Matrix.of v)ᵀᴴ * G * (Matrix.of v)ᵀ := by
  rw [Matrix.mul_assoc]
  ext i j
  simp [formGram, Matrix.mul_apply, dotProduct, mulVec]

/-- The exact change of the completed Gram norm when all short columns
are multiplied by the same scalar and the auxiliaries stay fixed. -/
theorem TwistedLattice.norm_det_completed_scale_short {V T J A : Type}
    [AddCommGroup V] [Module ℂ V] [One T] [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
    (L : TwistedLattice V T) (σ : ℂ ≃+* ℂ) (y : J → V) (z : A → V) (u : ℂ) :
    ‖(formGram (L.gramMatrix.map (↑))
      (L.conjCoord σ ∘ Sum.elim (fun j => u • y j) z)).det‖ =
    ‖σ u‖ ^ (2 * Fintype.card J) *
      ‖(formGram (L.gramMatrix.map (↑)) (L.conjCoord σ ∘ Sum.elim y z)).det‖ := by
  classical
  let X := (Matrix.of (L.conjCoord σ ∘ Sum.elim y z))ᵀ
  let p : J ⊕ A → ℂ := Sum.elim (fun _ => σ u) (fun _ => 1)
  have hSplit : (Matrix.of (L.conjCoord σ ∘ Sum.elim (fun j => u • y j) z))ᵀ = X * Matrix.diagonal p := by
    ext i j
    cases j <;> simp [X, p, Matrix.mul_diagonal, TwistedLattice.conjCoord,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  have hShape (G : Matrix L.Coord L.Coord ℂ) : (X * diagonal p)ᴴ * G * (X * diagonal p) =
      (diagonal p)ᴴ * (Xᴴ * G * X) * diagonal p := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [gram_eq_of_values, gram_eq_of_values, hSplit, hShape, det_mul, det_mul,
      det_conjTranspose, det_diagonal, norm_mul, norm_mul, norm_star]
  have hProd : ∏ j, p j = (σ u) ^ Fintype.card J := by
    rw [Fintype.prod_sum_type]
    simp [p]
  rw [hProd, norm_pow, pow_mul]
  ring

end New

end
