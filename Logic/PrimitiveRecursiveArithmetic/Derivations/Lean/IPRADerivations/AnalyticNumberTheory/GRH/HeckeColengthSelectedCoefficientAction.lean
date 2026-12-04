import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthCoefficientPrefixCorrectness
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthColumnPrefixRestriction

/-! The cumulative coefficient witness meets every prescribed original source restriction. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSelectedCoefficientAction

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthCoefficientPrefix (carryCoefficientPrefix)
open HeckeColengthCoefficientPrefixCorrectness (monic_coefficient_prefix_action)
open HeckeColengthColumnDivisibility (divisible_source_column_cell_at)
open HeckeColengthColumnPrefix (carryColumnPrefix)
open HeckeColengthColumnPrefixRestriction (monic_prescribed_selected_column_prefix_restriction)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthNormalizedColumn (divisibleResidueRow)
open HeckeColengthPackedMinor (modulus width order selectedMinor)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueMatrixCongruence (equal_residue_matrix_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSelectedPivot (selected_minor_source_column_reduced)
open TerminalJetResidueProducts (equalResidues)

set_option autoImplicit false
set_option maxHeartbeats 480000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The actual cumulative coefficient matrix sends the selected source
coordinates into the prescribed prime-power ideal of each carried column. -/
theorem monic_prescribed_selected_coefficient_action_divisible_at (p D S v W E H J N i l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (he : Γ ⊢[PRAAx] le (entry E J) (succ H)) (hJ : Γ ⊢[PRAAx] lt J N) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let A := selectedMinor P v W
    let m := order P
    let K := carryCoefficientPrefix P C A p E m N
    let Y := residueMatrixProduct P C K A m
    (Γ ⊢[PRAAx] le N m) →
    (Γ ⊢[PRAAx] lt i m) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] rem (entry (cell Y i J) l) (pw p (entry E J)) ≐ zero) := by
  intro q C P A m K Y hN hi hl
  let Q := modulus P
  let d := width P
  let b := pw p (entry E J)
  let t := pw p (monus (succ H) (entry E J))
  let X := carryColumnPrefix P C A p E m N
  let x := entry (cell X i J) l
  let y := entry (cell Y i J) l
  have hp : Γ ⊢[PRAAx] le one p := le_trans le_one_two (prime_of_test hpc).andE₁
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have QPos : Γ ⊢[PRAAx] le one Q := le_congr (.eqRefl one) fields.andE₁.eqSymm (pw_one_le hp (succ H))
  have bPos := pw_one_le hp (entry E J)
  have hJ' := lt_of_lt_of_le hJ hN
  have initial := selected_minor_source_column_reduced P v W zero QPos (lt_of_le_of_lt (zero_le J) hJ')
  have action := monic_coefficient_prefix_action p D S A E m H N hpc hD found hN initial
  have reside := equal_residue_matrix_at Q d m Y X i J action hi hJ'
  have compare : Γ ⊢[PRAAx] lt l d ⟶ rem y Q ≐ rem x Q := by
    ipra_simpa_inst [equalResidues, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, subst_ap2, x, y] using Prf.allE l reside
  have restr := monic_prescribed_selected_column_prefix_restriction p D S v W E H J N hpc hD found he hJ hN
  have cellRestr := divisible_source_column_cell_at Q d b X m J i hi restr
  have outcome : Γ ⊢[PRAAx] lt l d ⟶ lt x Q ⋏ rem x b ≐ zero := by
    ipra_simpa_inst [divisibleResidueRow, Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt, subst_entry,
      subst_ap2, ConciseIPRA.PTm.subst_zero, x] using Prf.allE l cellRestr
  have precision : Γ ⊢[PRAAx] Q ≐ b*t :=
    fields.andE₁.eqTrans ((congrAp2 powF (eq_add_of_le he) (.eqRefl p)).eqTrans (pw_add _ _ _))
  exact (rem_of_multiple_precision Q b t y QPos bPos precision).eqSymm.eqTrans
    ((congrAp2 remF (compare.impE hl) (.eqRefl b)).eqTrans
      ((rem_of_multiple_precision Q b t x QPos bPos precision).eqTrans (outcome.impE hl).andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSelectedCoefficientAction
