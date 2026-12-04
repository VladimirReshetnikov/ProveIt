import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithExponentWord
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithEliminationExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardArithmetic

/-! Read the exact emitted exponents and their total paid precision
in the natural interpretation of the original Smith computation. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithPaidExponentReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_decode)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit)
open HeckeColengthSmithElimination (smithElimination smithState smithStateField)
open HeckeColengthSmithEliminationDeterminant (smithDeterminantPaid smithStateDeterminant)
open HeckeColengthSmithEliminationExponent (monic_smith_paid_elimination_exponent)
open HeckeColengthSmithExponentWord (smithExponentWord smithExponentPrefixSum smith_emitted_sum_eq_register)
open StandardArithmetic (holds_le holds_lt eval_eq_single eval_sumF eval_inst2)
open StandardGaussianFiniteFolds (eval_numeral)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 510000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem read_exponent_total (P C p H A n U : PTm k) (ν : Fin k → ℕ) :
    termValue (smithExponentPrefixSum P C p H A n U n) ν =
      ∑ j : Fin (termValue n ν), termValue (entry (smithExponentWord P C p H A n U) (num j.val)) ν := by
  unfold smithExponentPrefixSum
  rw [eval_sumF, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← eval_numeral j.val ν, ← eval_inst2]
  have live := (holds_lt (num j.val) n ν).2 (by simpa only [eval_numeral] using j.isLt)
  unfold smithExponentWord
  exact (eval_eq_single ν live (sequence_decode _ Prf.hyp0)).symm

/-- The same exponents attached to the computed projected basis
satisfy the original total budget. -/
theorem read_paid_smith_exponent_budget (p D S A n H W : PTm k) (ν : Fin k → ℕ)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (trueΓ : ∀ f ∈ Γ, naturalTerms.Holds f ν) :
    let cap := succ H
    let q := pw p cap
    let C := monicProductWord q D (prescribedMonicWord p cap D)
    let P := rawPacketFromTensor q D C S
    let U := unitVector P
    let E := smithExponentWord P C p cap A n U
    (Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (∑ j : Fin (termValue n ν), termValue (entry E (num j.val)) ν) ≤ termValue H ν := by
  intro cap q C P U E canon paid
  let x := smithStateField (smithElimination P C p cap A n U n) 2
  have bound := (monic_smith_paid_elimination_exponent p D S A n H W n hpc hD found (le_refl n) canon paid).andE₁
  have read : termValue x ν = termValue (smithExponentPrefixSum P C p cap A n U n) ν :=
    naturalTerms_sound (smith_emitted_sum_eq_register P C p cap A n U n (le_refl n)) ν trueΓ
  have h := (holds_le x H ν).1 (naturalTerms_sound bound ν trueΓ)
  rw [read, read_exponent_total] at h
  exact h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithPaidExponentReading
