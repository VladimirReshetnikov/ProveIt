import New.UpperBound.Divisibility.PadicMarkedDeterminantPayment

/-! The marked selected source's matrix and determinant payment have
literal words in the same original residue basis. -/

noncomputable section

namespace New

open Padic IntermediateField Matrix Polynomial

set_option autoImplicit false
set_option maxHeartbeats 640000

variable {p : ℕ} [Fact p.Prime]
  (L : IntermediateField ℚ_[p] (PadicAlgCl p)) {m : ℕ} {F : ℤ_[p][X]}

private abbrev Integers := integralClosure ℤ_[p] L

private def sourceSquareEntry (B : Matrix (Fin m) (Fin m) (Integers L)) (z : Fin (m*m)) : Integers L :=
  let ij : Fin m × Fin m := finProdFinEquiv.symm z
  B ij.1 ij.2

/-- Encode the original marked source matrix in the literal row-major
layout consumed by the iPRA Smith program. -/
def padicSourceSquareWord (presentation : IsAdjoinRootMonic (Integers L) F) (h : ℕ)
    (B : Matrix (Fin m) (Fin m) (Integers L)) : ℕ :=
  padicMonicRawWord L presentation h (sourceSquareEntry L B)

/-- The original row and column address reads its actual residue class. -/
theorem padic_source_square_word_at (presentation : IsAdjoinRootMonic (Integers L) F) (h : ℕ)
    (B : Matrix (Fin m) (Fin m) (Integers L)) (i j : Fin m) :
    readPadicMonicWordRow L presentation h (padicSourceSquareWord L presentation h B)
      (F.natDegree*(j.val+m*i.val)) =
      Ideal.Quotient.mk (padicResidueIdeal L h) (B i j) := by
  let z : Fin (m*m) := finProdFinEquiv (i,j)
  have read := read_padic_monic_raw_word_row L presentation h (sourceSquareEntry L B) z
  simpa [padicSourceSquareWord, sourceSquareEntry, z] using read

variable [PadicPlace p]

/-- The source matrix and payment words have the exact readbacks
required by the closed Smith proof receiver. -/
theorem paid_marked_source_words (presentation : IsAdjoinRootMonic (Integers L) F)
    (A : Matrix (Fin m) (Fin m) embValRing) (B : Matrix (Fin m) (Fin m) (Integers L))
    (read : ∀ i j, padicIntegralClosureMap L (B i j) = ιₚ (A i j : ℂ))
    (e : ℕ) (detBound : A.det ∣ (p : embValRing)^e) :
    let h := e+1
    let Q := Ideal.Quotient.mk (padicResidueIdeal L h)
    ∃ AWord < (p^h)^((m*m)*F.natDegree), ∃ W < (p^h)^F.natDegree,
      (∀ i j, readPadicMonicWordRow L presentation h AWord (F.natDegree*(j.val+m*i.val)) = Q (B i j)) ∧
      (B.map Q).det * readPadicMonicWordRow L presentation h W 0 = (p : PadicResidueQuotient L h)^e := by
  intro h Q
  obtain ⟨W, bound, paid⟩ := padic_monic_paid_word_of_source_det L presentation A B read e detBound
  exact ⟨padicSourceSquareWord L presentation h B,
    padic_monic_raw_word_lt L presentation h (show 0 < h from Nat.succ_pos e) (sourceSquareEntry L B),
    W, bound, padic_source_square_word_at L presentation h B, paid⟩

end New

end
