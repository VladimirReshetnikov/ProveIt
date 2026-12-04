import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithGlobalLaplace
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithRowMatrix

/-! Match each next-source cell with the corresponding surviving
original-coordinate address in the effective left matrix product. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithSourceTransition

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot slot_bound slot_different)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthNormalizedColumn (divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor ordered_residue_minor_cell_at)
open HeckeColengthResiduePivotLaplace (clearedOutsidePivot)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSmithClearing (smithRowClear smithCrossClear smith_cross_clear_survivor_at)
open HeckeColengthSmithGlobalLaplace (monic_smith_global_column_cleared)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells smithMatrixMinimum smith_matrix_minimum_position)
open HeckeColengthSmithRowMatrix (smithRowMatrix monic_smith_row_matrix_action_at)
open HeckeColengthSourceMinimum (minimumValuationPosition)
open TerminalJetResidueProducts (zeroCoordinates subst_zeroCoordinates)

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The actual next smaller source matrix is the ordered minor of
the effective left product on all its live residue coordinates. -/
theorem monic_smith_source_transition_at (p D S A m H i j l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    let n := succ m
    let q := pw p (succ H)
    let F := prescribedMonicWord p (succ H) D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let Z := smithMatrixCells A n
    let t := minimumValuationPosition p (succ H) d Z (n*n)
    let a := quo t d
    let r := quo a n
    let c := rem a n
    let L := smithRowMatrix P C A r c n
    let X := smithCrossClear P C A r c n
    let next := orderedResidueMinor X m r c
    (Γ ⊢[PRAAx] lt (smithMatrixMinimum p (succ H) d A n) (succ H)) →
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d one Z (n*n)) →
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] entry (cell next i j) l ≐
      entry (cell (residueMatrixProduct P C L A n) (slot r i) (slot c j)) l) := by
  intro n q F C P Q d Z t a r c L X next strict reduced live
  let B := smithRowClear P C A r c n
  let i' := slot r i
  let j' := slot c j
  have hp := (prime_of_test hpc).andE₁
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have hd : Γ ⊢[PRAAx] le one d := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  have hn : Γ ⊢[PRAAx] le one n := Order.succ_le_succ (zero_le m)
  have loc := smith_matrix_minimum_position p (succ H) d A n hd hn
  have hr := loc.andE₁
  have hc := loc.andE₂.andE₁
  have hi' := slot_bound m r i hi
  have hj' := slot_bound m c j hj
  have cleared := monic_smith_global_column_cleared p D S A m H hpc hD found strict reduced
  have inst : Γ ⊢[PRAAx] lt i' n ⟶ neg (i' ≐ r) ⟶ zeroCoordinates (cell B i' c) d := by
    ipra_simpa_inst [clearedOutsidePivot, Fm.subst_imp, Fm.subst_eq, subst_neg, subst_lt, subst_cell,
      subst_zeroCoordinates, ConciseIPRA.PTm.subst_succ] using Prf.allE i' cleared
  have zeros := (inst.impE hi').impE (slot_different r i)
  have remains := smith_cross_clear_survivor_at P C A r c n i' j' l hc hi' hj' (slot_different c j) live zeros
  have left := monic_smith_row_matrix_action_at q D F S A r c n i' j' l hq hD fit hr hi' hj' live
  exact (entry_congr (ordered_residue_minor_cell_at X m r c i j hi hj) (.eqRefl l)).eqTrans
    (remains.eqTrans left.eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithSourceTransition
