import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthPrescribedMonicReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthRawPivotUnitReading

/-! The generated Smith packet has the original prime-power modulus and selected monic relation. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithRootReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open StandardArithmetic (eval_pw eval_succ)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicTensorReading (residueMonicPolynomial)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPrescribedMonicReading (prescribed_monic_word_polynomial)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open Polynomial
open scoped BigOperators Polynomial

set_option autoImplicit false
set_option maxHeartbeats 300000

variable {k : ℕ} {e : Fin k → ℕ}

/-- At one extra digit beyond the source cost, the actual packet has
the same quotient modulus, power-basis width and monic relation
as the original marked presentation. -/
theorem read_generated_smith_root_polynomial (p D S H : PTm k)
    (hp : 1 < termValue p e) :
    let q := pw p (succ H)
    let F := prescribedMonicWord p (succ H) D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let W := termValue (firstMonicIrreducibleWord p D) e
    termValue (modulus P) e = (termValue p e)^(termValue H e+1) ∧
      termValue (width P) e = termValue D e ∧
      residueMonicPolynomial (termValue (modulus P) e) (termValue (width P) e) (termValue F e) =
        Polynomial.X^(termValue D e) +
          ∑ i ∈ Finset.range (termValue D e), monomial i
            (((W / (termValue p e)^i) % termValue p e : ℕ) : ZMod (termValue (modulus P) e)) := by
  intro q F C P W
  have fields := raw_packet_tensor_unit_fields (Γ := []) q D C S
  have readQ : termValue (modulus P) e = (termValue p e)^termValue (succ H) e :=
    (StandardArithmetic.eval_eq e fields.andE₁).trans (eval_pw p (succ H) e)
  have readD : termValue (width P) e = termValue D e := StandardArithmetic.eval_eq e fields.andE₂.andE₁
  refine ⟨readQ.trans (by rw [eval_succ]), readD, ?_⟩
  rw [readQ, readD]
  exact prescribed_monic_word_polynomial p (succ H) D e hp (by rw [eval_succ]; exact Nat.succ_pos _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithRootReading
