import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthLocalizedRows

/-!
# Read the generated raw input in the source residue ring
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthLocalizedRowsReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueAlgebra (readResidueVector)
open HeckeColengthSelectedDeterminant (residue_word_vector_at)
open HeckeColengthRawResidueInput (rawInputVector)
open HeckeColengthLocalizedQuotient (wordVector)
open HeckeColengthLocalizedRows (localizedRow localizedRowsWord localized_rows_at)
open StandardArithmetic (holds_le holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)

set_option autoImplicit false
set_option maxHeartbeats 360000

variable {k : ℕ}

/-- The raw edge reader on the generated packet agrees with the
bounded quotient evaluator at every live source ordinal. -/
theorem localized_rows_read {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C n m rows a : PTm k)
    (hq : 0 < termValue (modulus P) e) (hd : 0 < termValue (width P) e)
    (ha : termValue a e < termValue m e) (basis : Fin (termValue (width P) e) → K) :
    readResidueVector φ (rawInputVector P (localizedRowsWord P C n m rows) a) (width P) basis =
      readResidueVector φ (wordVector P (localizedRow P C n rows a)) (width P) basis := by
  unfold readResidueVector
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  let L : PTm k := num l.val
  let Δ := [lt L (width P), lt a m, le one (width P), le one (modulus P)]
  have proof := localized_rows_at (Γ := Δ) P C n m rows a L
    Prf.hyp0.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0
  have source := proof.eqTrans
    (residue_word_vector_at (modulus P) (width P) (localizedRow P C n rows a) L Prf.hyp0).eqSymm
  have hL := (holds_lt L (width P) e).2 (by simpa only [L, eval_numeral] using l.isLt)
  have hA := (holds_lt a m e).2 ha
  have hOne : termValue (one : PTm k) e = 1 := eval_numeral 1 e
  have hD := (holds_le one (width P) e).2 (hOne.symm ▸ hd)
  have hQ := (holds_le one (modulus P) e).2 (hOne.symm ▸ hq)
  have h := naturalTerms_sound source e (by simp [Δ, hL, hA, hD, hQ])
  change termValue (entry (rawInputVector P (localizedRowsWord P C n m rows) a) L) e =
    termValue (entry (wordVector P (localizedRow P C n rows a)) L) e at h
  rw [h]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthLocalizedRowsReading
