import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Inverse.HeckeColengthSmithInverseProduct
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithBasisAction
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithColumnAction
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithKilledColumnTest

/-! The ordinary matrix product of the computed inverse and forward
Smith coefficients acts as the identity on the same basis coordinates. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithUndoProduct

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryPrefix (fixedCarryShearPrefix subst_fixedCarryShearPrefix)
open HeckeColengthCarryPrefixCells
  (fixed_carry_shear_prefix_pivot_cell_at fixed_carry_shear_prefix_nonpivot_cell_at)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (subst_pivotMatrix subst_sourceColumn)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect residue_matrix_product_rect_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithBasisAction (monic_smith_basis_rect_action_at)
open HeckeColengthSmithColumnAction (smithColumnAgreement smith_column_action_at)
open HeckeColengthSmithInverseProduct (monic_smith_inverse_product_at)
open HeckeColengthSmithKilledColumnTest (zeroColumnContext shiftTwo zero_column_hyp
  zero_column_row_bound zero_column_digit_bound)
open HeckeColengthSmithRowInverse (smithRowInverseMatrix smithRectangularRowUndo smith_rectangular_row_undo_at)
open HeckeColengthSmithRowMatrix (smithRowMatrix)

set_option autoImplicit false
set_option maxHeartbeats 940000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The basis's ordinary forward coefficient product and its bounded
row shear agree modulo the original packet at every live coordinate. -/
theorem monic_smith_forward_prefix_at (q D F S A B r c n N i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (capacity : Γ ⊢[PRAAx] le n N) (hr : Γ ⊢[PRAAx] lt r n) (hi : Γ ⊢[PRAAx] lt i n)
    (hj : Γ ⊢[PRAAx] lt j N) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let L := smithRowMatrix P C A r c n
    let forward := residueMatrixProductRect P C L B n N
    let shear := fixedCarryShearPrefix P C B L N r n
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] rem (entry (cell forward i j) l) Q ≐ rem (entry (cell shear i j) l) Q) := by
  intro C P Q L forward shear hl
  have pos := Common.pos_of_one_le (raw_packet_modulus_positive q D C S (le_trans le_one_two hq))
  have hrN := lt_of_lt_of_le hr capacity
  have hiN := lt_of_lt_of_le hi capacity
  have read := monic_smith_basis_rect_action_at q D F S A B r c n N i j l hq hD hF hr hi hj hl
  refine .orE (eq_or_ne i r) ?_ ?_
  · let Δ := (i ≐ r) :: Γ
    have same : Δ ⊢[PRAAx] i ≐ r := Prf.hyp0
    have pivot : Δ ⊢[PRAAx] cell shear i j ≐ cell B r j :=
      (entry_congr (entry_congr (.eqRefl shear) same) (.eqRefl j)).eqTrans
        (fixed_carry_shear_prefix_pivot_cell_at P C B L N r n j hrN hj).wk
    have value := read.wk.andE₁.impE same
    exact (congrAp2 remF value (.eqRefl Q)).eqTrans
      ((rem_rem' _ pos.wk).eqTrans (congrAp2 remF (entry_congr pivot.eqSymm (.eqRefl l)) (.eqRefl Q)))
  · let Δ := neg (i ≐ r) :: Γ
    have off : Δ ⊢[PRAAx] neg (i ≐ r) := Prf.hyp0
    have cellRead := fixed_carry_shear_prefix_nonpivot_cell_at P C B L N r n i j hrN.wk hiN.wk hj.wk hi.wk off
    have value := (read.wk.andE₂.impE off).eqTrans (entry_congr cellRead.eqSymm (.eqRefl l))
    exact congrAp2 remF value (.eqRefl Q)

/-- The original inverse coefficient matrix times the original coefficient
matrix recovers the ambient coordinate of any active operand row. -/
theorem monic_smith_inverse_after_forward_at (q D F S A B r c n N i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (capacity : Γ ⊢[PRAAx] le n N)
    (hr : Γ ⊢[PRAAx] lt r n) (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j N) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let L := smithRowMatrix P C A r c n
    let G := smithRowInverseMatrix P C A r c n
    let forward := residueMatrixProductRect P C L B n N
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C G forward n N) i j) l ≐
      rem (entry (cell B i j) l) Q) := by
  intro C P Q L G forward hl
  let d := width P
  let shear := fixedCarryShearPrefix P C B L N r n
  have positive := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have agree : Γ ⊢[PRAAx] smithColumnAgreement Q d forward shear n j j := by
    refine .allI (.impI (.allI (.impI ?_)))
    let Δ := zeroColumnContext d n Γ
    let q' := shiftTwo q
    let D' := shiftTwo D
    let F' := shiftTwo F
    let S' := shiftTwo S
    let A' := shiftTwo A
    let B' := shiftTwo B
    let C' := monicProductWord q' D' F'
    let P' := rawPacketFromTensor q' D' C' S'
    let r' := shiftTwo r
    let c' := shiftTwo c
    let n' := shiftTwo n
    let N' := shiftTwo N
    let j' := shiftTwo j
    let u : PTm (k+2) := var 1
    let v : PTm (k+2) := var 0
    have qPos : Δ ⊢[PRAAx] le two q' := by
      simpa only [q', shiftTwo, Fm.shift, Syn.shift, subst_le, two,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using zero_column_hyp d n hq
    have deg : Δ ⊢[PRAAx] le one D' := by
      simpa only [D', shiftTwo, Fm.shift, Syn.shift, subst_le, one,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using zero_column_hyp d n hD
    have fit : Δ ⊢[PRAAx] lt F' (pw q' D') := by
      simpa only [F', q', D', shiftTwo, Fm.shift, Syn.shift, subst_lt, pw, subst_ap2] using zero_column_hyp d n hF
    have cap : Δ ⊢[PRAAx] le n' N' := by
      simpa only [n', N', shiftTwo, Fm.shift, Syn.shift, subst_le] using zero_column_hyp d n capacity
    have pivot : Δ ⊢[PRAAx] lt r' n' := by
      simpa only [r', n', shiftTwo, Fm.shift, Syn.shift, subst_lt] using zero_column_hyp d n hr
    have col : Δ ⊢[PRAAx] lt j' N' := by
      simpa only [j', N', shiftTwo, Fm.shift, Syn.shift, subst_lt] using zero_column_hyp d n hj
    have coord : Δ ⊢[PRAAx] lt v (width P') := by
      simpa only [Δ, v, d, P, C, P', C', q', D', F', S', shiftTwo, Syn.shift, width, subst_fstT, subst_sndT,
        subst_rawPacketFromTensor, subst_monicProductWord] using zero_column_digit_bound (Γ := Γ) d n
    have check := monic_smith_forward_prefix_at q' D' F' S' A' B' r' c' n' N' u j' v
      qPos deg fit cap pivot (zero_column_row_bound (Γ := Γ) d n) col coord
    simpa only [Δ, u, v, q', D', F', S', A', B', r', c', n', N', j', forward, shear, L, Q, d, P, C, shiftTwo, Syn.shift,
      subst_cell, subst_entry, subst_residueMatrixProductRect, subst_fixedCarryShearPrefix, zeroColumnContext, modulus, width, subst_fstT,
      subst_sndT, subst_rawPacketFromTensor, subst_monicProductWord, smithRowMatrix, subst_pivotMatrix,
      subst_sourceColumn, rem, subst_ap2, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ,
      Syn.subst_var, Fin.succ_zero_eq_one] using check
  have transform := smith_column_action_at P C G forward shear n N N i j j l positive hi hj hj hl agree
  have inverse := monic_smith_inverse_product_at q D F S A shear r c n N i j l hq hD hF capacity hr hi hj hl
  exact transform.eqTrans (inverse.eqTrans (smith_rectangular_row_undo_at P C A B r c n N i j l positive capacity hr hi hj hl))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithUndoProduct
