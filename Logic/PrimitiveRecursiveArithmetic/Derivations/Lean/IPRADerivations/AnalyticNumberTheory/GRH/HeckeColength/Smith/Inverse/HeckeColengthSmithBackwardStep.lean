import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Inverse.HeckeColengthSmithBackwardBasis
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Inverse.HeckeColengthSmithBackfillProduct
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Inverse.HeckeColengthSmithUndoProduct
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixAssociative

/-! The next actual backward coefficient product recovers one more
stage of the original active Smith basis on the same emitted rows. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBackwardStep

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive raw_packet_tensor_unit_fields)
open HeckeColengthResidueMatrixAssociative (monic_residue_matrix_product_two_width_assoc_at)
open HeckeColengthResidueMatrixIdentity (residueIdentity)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSmithBackfillProduct (monic_smith_backfill_product_column)
open HeckeColengthSmithBackwardBasis (smithBasisBackward smithBasisRetreat smith_basis_backward_succ smith_basis_backward_clock)
open HeckeColengthSmithBasisInsertion (insertBasisRow)
open HeckeColengthSmithBasisPrefix (smithBasisPrefix smithEmittedBasis deleteBasisRow)
open HeckeColengthSmithColumnAction (smithColumnAgreement smith_column_action_at)
open HeckeColengthSmithElimination (smithElimination smithStateField)
open HeckeColengthSmithEliminationWidth (smith_elimination_width_succ)
open HeckeColengthSmithEmittedProjection (smith_emitted_basis_row_readback)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells smith_matrix_minimum_position)
open HeckeColengthSmithNextSourceReadback (smith_next_basis_readback)
open HeckeColengthSmithRowInverse (smithRowInverseMatrix)
open HeckeColengthSmithRowMatrix (smithRowMatrix)
open HeckeColengthSmithUndoProduct (monic_smith_inverse_after_forward_at)
open HeckeColengthSourceMinimum (minimumValuationPosition)

set_option autoImplicit false
set_option maxHeartbeats 950000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- On the next computed backward clock, the literal matrix of
coefficients times the emitted basis reads the preceding active basis
at every now restored coordinate. -/
theorem monic_smith_backward_step_at (q D F S p H A n U s i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (live : Γ ⊢[PRAAx] lt s n) (hi : Γ ⊢[PRAAx] lt i (succ s)) (hj : Γ ⊢[PRAAx] lt j n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let t := monus n (succ s)
    let old := monus n s
    let E := smithEmittedBasis P C p H A n U
    let K := smithBasisBackward P C p H A n U s
    let B₀ := smithBasisPrefix P C p H A n U old
    let B := smithBasisPrefix P C p H A n U t
    let recovered := residueMatrixProductRect P C K E n n
    let next := smithBasisBackward P C p H A n U (succ s)
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] smithColumnAgreement Q d recovered B₀ s j j) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C next E n n) i j) l ≐ rem (entry (cell B i j) l) Q) := by
  intro C P Q d t old E K B₀ B recovered next hl prior
  let state := smithElimination P C p H A n U t
  let M := smithStateField state 0
  let m := pred (smithStateField state 1)
  let w := succ m
  let a := quo (minimumValuationPosition p H d (smithMatrixCells M w) (w*w)) d
  let r := quo a w
  let c := rem a w
  let L := smithRowMatrix P C M r c w
  let V := residueMatrixProductRect P C L B w n
  let G := smithRowInverseMatrix P C M r c w
  let R := insertBasisRow K (entry (residueIdentity P n) t) m r
  let past := residueMatrixProductRect P C R E n n
  let retreat := residueMatrixProductRect P C G R w n
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have hd := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  have positive := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have clock := smith_basis_backward_clock P C p H A n U s live
  have ht : Γ ⊢[PRAAx] lt t n := clock.andE₁
  have mEq : Γ ⊢[PRAAx] m ≐ s := (congrPred clock.andE₂.andE₂).eqTrans (pred_succ s)
  have wEq := congrSucc mEq
  have widthCap : Γ ⊢[PRAAx] le w n := le_congr wEq.eqSymm (.eqRefl n) live
  have rowi : Γ ⊢[PRAAx] lt i w := lt_congr (.eqRefl i) wEq.eqSymm hi
  have stageRow := (smith_matrix_minimum_position p H d M w hd (Order.succ_le_succ (zero_le m))).andE₁
  have fromClock : Γ ⊢[PRAAx] B₀ ≐ smithBasisPrefix P C p H A n U (succ t) := by
    ipra_congr (smithBasisPrefix (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [.eqRefl P, .eqRefl C, .eqRefl p, .eqRefl H, .eqRefl A, .eqRefl n, .eqRefl U, clock.andE₂.andE₁.eqSymm]
  have residual := fromClock.eqTrans (smith_next_basis_readback P C p H A n U t
    (smith_elimination_width_succ P C p H A n U t ht))
  have pivot := smith_emitted_basis_row_readback P C p H A n U t ht
  have align := monic_smith_backfill_product_column q D F S E K V B₀ m s n t r j hq hD hF widthCap
    (le_congr mEq.eqSymm (.eqRefl s) (le_refl s)) ht stageRow hj pivot residual prior
  have become : Γ ⊢[PRAAx] next ≐ retreat := smith_basis_backward_succ P C p H A n U s
  have read : Γ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C next E n n) i j) l ≐
      entry (cell (residueMatrixProductRect P C retreat E n n) i j) l := by
    ipra_congr (entry (cell (residueMatrixProductRect (var 0) (var 1) (var 2) (var 3) (var 4) (var 4))
      (var 5) (var 6)) (var 7) : PTm 8)
      with [.eqRefl P, .eqRefl C, become, .eqRefl E, .eqRefl n, .eqRefl i, .eqRefl j, .eqRefl l]
  have assoc := monic_residue_matrix_product_two_width_assoc_at q D F S G R E w n n i j l
    hq hD hF rowi widthCap hj hl
  have cmp := smith_column_action_at P C G past V w n n i j j l positive rowi hj hj hl align
  have undo := monic_smith_inverse_after_forward_at q D F S M B r c w n i j l
    hq hD hF widthCap stageRow rowi hj hl
  exact read.eqTrans (assoc.eqTrans (cmp.eqTrans undo))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBackwardStep
