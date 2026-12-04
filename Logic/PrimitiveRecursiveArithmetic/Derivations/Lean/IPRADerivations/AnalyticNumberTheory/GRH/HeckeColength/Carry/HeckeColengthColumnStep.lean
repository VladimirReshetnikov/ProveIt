import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryScale
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPrescribedPivot

/-!
# One original prime-power colength restriction

The chosen carrying matrix has the prescribed scalar determinant.
Its action puts the original source coordinate in the corresponding
prime-power ideal. Both readings use the same generated residue packet.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnStep

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryScale (scaledCarryTable monic_scaled_carry_pivot_at monic_scaled_carry_source_column_at)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicUnitReading (monic_raw_packet_pivot_determinant)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthNormalizedColumn (divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (sourceColumn unitVector)
open HeckeColengthPivotSelection (choosePivot carryColumn chosen_pivot_clears_column)
open HeckeColengthPrescribedPivot (monic_prescribed_source_pivot_live)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open HeckeColengthQuotientWitness (scaledUnit)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 490000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem rem_scaled_coordinate_zero (q a t x : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (ha : Γ ⊢[PRAAx] le one a) (precision : Γ ⊢[PRAAx] q ≐ a*t) :
    Γ ⊢[PRAAx] rem (rem (a*x) q) a ≐ zero :=
  (rem_of_multiple_precision q a t (a*x) hq ha precision).eqTrans
    ((congrAp2 remF (zero_add _).eqSymm (.eqRefl a)).eqTrans
      ((rem_add_mul' (Common.pos_of_one_le ha)).eqTrans (rem_zero a)))

/-- The actual search supplies the pivot for one colength restriction.
The coefficient determinant is the scalar `p^e` in the original basis,
and the same carrying action makes the chosen coordinate divisible by it. -/
theorem monic_prescribed_column_step_at (p D S A n c e H i l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (hc : Γ ⊢[PRAAx] lt c n) (hi : Γ ⊢[PRAAx] lt i n) (he : Γ ⊢[PRAAx] le e (succ H)) :
    let q := pw p (succ H)
    let F := prescribedMonicWord p (succ H) D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let a := pw p e
    let Z := sourceColumn A n c
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one Z n) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx]
      entry (residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P)
        (carryColumn P C A a n c) n) l ≐ entry (scaledUnit P a) l ⋏
      rem (entry (cell (scaledCarryTable P C A a n c) i c) l) a ≐ zero) := by
  intro q F C P a Z reduced hl
  let Q := modulus P
  let d := width P
  let r := choosePivot P C Z n
  let B := scaledCarryTable P C A a n c
  have hp : Γ ⊢[PRAAx] le two p := (prime_of_test hpc).andE₁
  have pLeq : Γ ⊢[PRAAx] le p q := le_base_pw (Order.lt_succ_of_le (zero_le H))
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp pLeq
  have fit : Γ ⊢[PRAAx] lt F (pw q D) :=
    lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have qPos : Γ ⊢[PRAAx] le one Q := le_congr (.eqRefl one) fields.andE₁.eqSymm (le_trans le_one_two hq)
  have aPos : Γ ⊢[PRAAx] le one a := pw_one_le (le_trans le_one_two hp) e
  have hn : Γ ⊢[PRAAx] le one n := le_trans (Order.succ_le_succ (zero_le c)) hc
  have live : Γ ⊢[PRAAx] lt r n := monic_prescribed_source_pivot_live p D S A c n H hpc hD hn found reduced
  have det := monic_raw_packet_pivot_determinant q D F S Z a r n l hq hD fit live
    (lt_congr (.eqRefl l) fields.andE₂.andE₁ hl)
  refine .andI det (.orE (eq_or_ne i r) ?_ ?_)
  · have changeRow : (i ≐ r) :: Γ ⊢[PRAAx] entry (cell B i c) l ≐ entry (cell B r c) l :=
      entry_congr (entry_congr (entry_congr (.eqRefl B) Prf.hyp0) (.eqRefl c)) (.eqRefl l)
    have atPivot := monic_scaled_carry_pivot_at q D F S A a n c c l hq hD fit hc live hl
    have precision : Γ ⊢[PRAAx] Q ≐ a * pw p (monus (succ H) e) :=
      fields.andE₁.eqTrans ((congrAp2 powF (eq_add_of_le he) (.eqRefl p)).eqTrans (pw_add _ _ _))
    exact (congrAp2 remF (changeRow.eqTrans atPivot.wk) (.eqRefl a)).eqTrans
      (rem_scaled_coordinate_zero _ _ _ _ qPos aPos precision).wk
  · have unchanged := monic_scaled_carry_source_column_at q D F S A a n c i l hq hD fit hi hc live hl
    have clear := chosen_pivot_clears_column P C A a n c i l qPos.wk live.wk hi.wk hl.wk Prf.hyp0
    exact (congrAp2 remF (unchanged.wk.eqTrans clear) (.eqRefl a)).eqTrans (rem_zero a)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnStep
