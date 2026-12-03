import New.Congruences.Selmer.SelmerIntegralCoefficientMap
import New.UpperBound.Divisibility.EdgeColengthQuotientReadback
import New.UpperBound.Divisibility.PadicResidueMonicWords

/-!
# Words of actual evaluated Selmer coefficients
-/

noncomputable section

namespace New.Selmer

open Padic Module MvPolynomial
open scoped Polynomial

set_option autoImplicit false
set_option maxHeartbeats 520000

variable {ℓ : ℕ} [ThePrime ℓ] {r k σ R : Type*} [CommRing R] {m : ℕ}

/-- Pack selected entries of the original evaluated Selmer matrix
in the integral basis of its actual auxiliary coefficient ring.
This works also when the local field is ramified. -/
theorem selmer_evaluated_residue_word_reads
    (O : CoeffRing ℓ) (K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (hK : ∀ x : PadicAlgCl ℓ, x ∈ O.val ↔ ‖x‖ ≤ 1 ∧ x ∈ K.toIntermediateField)
    (A : Matrix r k (MvPolynomial σ R)) (e : R →+* ↑O) (x : σ → ↑O)
    (slots : Fin m → r × k) (h : ℕ) (hh : 0 < h) :
    let L := K.toIntermediateField
    let matrix := A.map (eval₂Hom e x)
    let a : Fin m → integralClosure ℤ_[ℓ] L := fun i ↦
      selmerCoefficientIntegralEquiv O K hK (matrix (slots i).1 (slots i).2)
    let W := vacuumSampleResidueWord L h a
    W < (ℓ^h)^(m*finrank ℚ_[ℓ] L) ∧ ∀ i : Fin m,
      readPadicResidueWordRow L h W (finrank ℚ_[ℓ] L*i.val) =
        selmerCoefficientQuotientEquiv O K hK h
          (Ideal.Quotient.mk (Ideal.span {(ℓ ^ h : ↑O)}) (matrix (slots i).1 (slots i).2)) := by
  dsimp only
  constructor
  · exact vacuumSampleResidueWord_lt _ _ _ hh le_rfl _
  · intro i
    rw [selmerCoefficientQuotientEquiv_mk]
    exact readPadicResidueWordRow_eq _ _ _ _ _ (vacuumSampleResidueWord_digit _ _ _ i)

/-- For a Selmer coefficient ring with a prescribed monic basis,
make the word with the power-basis coordinates of the actual
evaluated entries. -/
theorem selmer_evaluated_monic_word_reads
    (O : CoeffRing ℓ) (K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (hK : ∀ x : PadicAlgCl ℓ, x ∈ O.val ↔ ‖x‖ ≤ 1 ∧ x ∈ K.toIntermediateField)
    {F : ℤ_[ℓ][X]} (basis : IsAdjoinRootMonic (integralClosure ℤ_[ℓ] K.toIntermediateField) F)
    (A : Matrix r k (MvPolynomial σ R)) (e : R →+* ↑O) (x : σ → ↑O)
    (slots : Fin m → r × k) (h : ℕ) (hh : 0 < h) :
    let L := K.toIntermediateField
    let matrix := A.map (eval₂Hom e x)
    let a : Fin m → integralClosure ℤ_[ℓ] L := fun i ↦
      selmerCoefficientIntegralEquiv O K hK (matrix (slots i).1 (slots i).2)
    let W := padicMonicRawWord L basis h a
    W < (ℓ^h)^(m*F.natDegree) ∧ ∀ i : Fin m,
      readPadicMonicWordRow L basis h W (F.natDegree*i.val) =
        selmerCoefficientQuotientEquiv O K hK h
          (Ideal.Quotient.mk (Ideal.span {(ℓ ^ h : ↑O)}) (matrix (slots i).1 (slots i).2)) := by
  dsimp only
  constructor
  · exact padic_monic_raw_word_lt _ basis h hh _
  · intro i
    rw [selmerCoefficientQuotientEquiv_mk]
    exact read_padic_monic_raw_word_row _ basis h _ i

end New.Selmer

end
