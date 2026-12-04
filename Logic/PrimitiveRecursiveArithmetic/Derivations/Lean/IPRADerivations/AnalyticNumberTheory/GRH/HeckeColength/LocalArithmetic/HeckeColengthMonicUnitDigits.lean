import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicUnitReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicCommutative
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueUnitLaws

/-! The computed monic packet unit has its exact coefficient digits. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicUnitDigits

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicUnitReading (monic_candidate_one_accepted monic_tensor_unit_search_succeeds power_digit)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields raw_packet_tensor_unit_certified)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthResidueUnitLaws (certified_left_unit_at)
open HeckeColengthResidueUnitSearch (unitBit subst_unitBit)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)

set_option autoImplicit false
set_option maxHeartbeats 540000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The actual searched unit in the generated packet is the constant
polynomial one in every live coordinate of its original basis. -/
theorem monic_raw_unit_digit_at (q D F S l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (unitVector P) l ≐ eqb l zero) := by
  intro C P hl
  let Q := modulus P
  let d := width P
  let U := unitVector P
  let V := residueWordVector Q d one
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have Q₂ : Γ ⊢[PRAAx] le two Q := le_congr (.eqRefl two) fields.andE₁.eqSymm hq
  have QPos : Γ ⊢[PRAAx] le one Q := le_trans le_one_two Q₂
  have dPos : Γ ⊢[PRAAx] le one d := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  have rangeEq : Γ ⊢[PRAAx] pw Q d ≐ pw q D := congrAp2 powF fields.andE₂.andE₁ fields.andE₁
  have own := monic_candidate_one_accepted P F Q₂ dPos (lt_congr (.eqRefl F) rangeEq.eqSymm hF)
  have CExact : Γ ⊢[PRAAx] monicProductWord Q d F ≐ C := by
    ipra_congr (monicProductWord (var 0) (var 1) (var 2) : PTm 3)
      with [fields.andE₁, fields.andE₂.andE₁, .eqRefl F]
  have test : Γ ⊢[PRAAx] unitBit P (monicProductWord Q d F) one ≐ unitBit P C one := by
    ipra_congr (unitBit (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl P, CExact, .eqRefl one]
  have oneGood := test.eqSymm.eqTrans own
  have searched := raw_packet_tensor_unit_certified q D C S (monic_tensor_unit_search_succeeds q D F hq hD hF)
  have left := certified_left_unit_at P C one U l QPos oneGood hl
  have right := certified_left_unit_at P C (unitWord P) V l QPos searched hl
  have commute := monic_raw_product_vector_comm q D F S V U (le_trans le_one_two hq) hD
  have same := left.eqSymm.eqTrans ((entry_congr commute (.eqRefl l)).eqTrans right)
  have uDigit := residue_word_vector_at Q d (unitWord P) l hl
  have vDigit := residue_word_vector_at Q d one l hl
  have pos := Common.pos_of_one_le QPos
  have uReduced := (rem_eq_of_eq_rem pos uDigit).eqTrans uDigit.eqSymm
  have vReduced := (rem_eq_of_eq_rem pos vDigit).eqTrans vDigit.eqSymm
  exact uReduced.eqSymm.eqTrans (same.eqTrans (vReduced.eqTrans (vDigit.eqTrans
    ((digit_congr (.eqRefl Q) (pw_zero Q).eqSymm (.eqRefl l)).eqTrans (power_digit Q zero l Q₂)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicUnitDigits
