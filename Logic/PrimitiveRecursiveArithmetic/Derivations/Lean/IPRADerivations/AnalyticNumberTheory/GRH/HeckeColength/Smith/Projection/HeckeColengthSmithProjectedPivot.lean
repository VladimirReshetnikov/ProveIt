import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithBasisTransport
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithNextMinimum

/-! At its selected row the effective basis projection of the original
source satisfies the actual minimum's prime-power restriction. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithProjectedPivot

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (remainder_small)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthNormalizedColumn (divisibleSourceColumn divisible_residue_row_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields raw_packet_modulus_positive)
open HeckeColengthResidueMatrixAssociative (monic_residue_matrix_product_two_width_assoc_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSmithBasisAction (monic_smith_basis_rect_action_at)
open HeckeColengthSmithColumnAction (smithColumnAgreement smith_column_action_at)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells smithMatrixMinimum smith_matrix_minimum_position
  smith_matrix_cell_divisible_at_minimum)
open HeckeColengthSmithNextMinimum (reduced_matrix_cell)
open HeckeColengthSmithRowMatrix (smithRowMatrix)
open HeckeColengthSourceMinimum (minimumValuationPosition)

set_option autoImplicit false
set_option maxHeartbeats 760000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The finalized basis row has the exact pivot divisibility on each
current live column of the original selected source matrix. -/
theorem monic_smith_projected_pivot_divides_at (p D S A B O columns n N H j l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] le one n) (bound : Γ ⊢[PRAAx] le n N) (hj : Γ ⊢[PRAAx] lt j n) :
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
    let B₁ := residueMatrixProductRect P C L B n N
    let original := entry columns j
    let before := residueMatrixProductRect P C B O N N
    let projected := residueMatrixProductRect P C B₁ O N N
    let e := smithMatrixMinimum p (succ H) d A n
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d one Z (n*n)) →
    (Γ ⊢[PRAAx] lt original N) →
    (Γ ⊢[PRAAx] smithColumnAgreement Q d A before n j original) →
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] rem (entry (cell projected r original) l) (pw p e) ≐ zero) := by
  intro q F C P Q d Z t a r c L B₁ original before projected e reduced origin agree live
  have hp := (prime_of_test hpc).andE₁
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have positive := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have hd : Γ ⊢[PRAAx] le one d := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  have hr := (smith_matrix_minimum_position p (succ H) d A n hd hn).andE₁
  have reducedCell := reduced_matrix_cell Q d A n r j hn hr hj reduced
  have factor := smith_matrix_cell_divisible_at_minimum p (succ H) Q d A n r j hd hn hr hj reducedCell
  have digit := divisible_residue_row_at Q d (pw p e) (cell A r j) l factor live
  have left := (monic_smith_basis_rect_action_at q D F S A A r c n n r j l hq hD fit hr hr hj live).andE₁.impE (.eqRefl r)
  have rel := smith_column_action_at P C L A before n n N r j original l positive hr hj origin live agree
  have compose := monic_residue_matrix_product_two_width_assoc_at q D F S L B O n N N
    r original l hq hD fit hr bound origin live
  have read := compose.eqTrans (rel.eqSymm.eqTrans (left.eqTrans
    (remainder_small Q (entry (cell A r j) l) positive digit.andE₁)))
  exact (congrAp2 remF read (.eqRefl (pw p e))).eqTrans digit.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithProjectedPivot
