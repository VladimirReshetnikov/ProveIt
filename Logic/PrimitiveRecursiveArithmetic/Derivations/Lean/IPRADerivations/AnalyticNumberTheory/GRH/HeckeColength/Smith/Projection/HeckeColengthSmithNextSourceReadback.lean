import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithSourceColumns

/-! At the successor active width, read the same original column,
basis coefficients and computed next source matrix that elimination uses. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithNextSourceReadback

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot subst_slot)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthPackedMinor (width)
open HeckeColengthPivotMatrix (subst_pivotMatrix subst_sourceColumn)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor)
open HeckeColengthSmithBasisPrefix
  (smithBasisPrefix smithBasisAdvance smithBasisPivotRow smithBasisPivotColumn
    deleteBasisRow subst_deleteBasisRow smith_basis_prefix_succ)
open HeckeColengthSmithClearing (smithCrossClear)
open HeckeColengthSmithElimination
  (smithAdvance smithElimination smithStateField subst_smithStateField smith_state_field_at smith_elimination_succ)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells subst_smithMatrixCells)
open HeckeColengthSmithRowMatrix (smithRowMatrix)
open HeckeColengthSmithSourceColumns
  (smithColumnPrefix smith_column_prefix_succ smith_column_advance_at)
open HeckeColengthSourceMinimum (minimumValuationPosition subst_minimumValuationPosition)

set_option autoImplicit false
set_option maxHeartbeats 760000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The pivot can be read at an equal live width of the same source matrix. -/
theorem smith_pivot_ordinals_at_width (P p H state w : PTm k)
    (hw : Γ ⊢[PRAAx] smithStateField state 1 ≐ w) :
    let A := smithStateField state 0
    let d := width P
    let a := quo (minimumValuationPosition p H d (smithMatrixCells A w) (w*w)) d
    Γ ⊢[PRAAx] smithBasisPivotRow P p H state ≐ quo a w ⋏
      smithBasisPivotColumn P p H state ≐ rem a w := by
  intro A d a
  refine .andI ?_ ?_
  · change Γ ⊢[PRAAx] quo (quo (minimumValuationPosition p H d
      (smithMatrixCells A (smithStateField state 1)) (smithStateField state 1 * smithStateField state 1)) d)
      (smithStateField state 1) ≐ quo a w
    ipra_congr (quo (quo (minimumValuationPosition (var 0) (var 1) (var 2)
      (smithMatrixCells (var 3) (var 4)) (var 4 * var 4)) (var 2)) (var 4) : PTm 5)
      with [.eqRefl p, .eqRefl H, .eqRefl d, .eqRefl A, hw]
  · change Γ ⊢[PRAAx] rem (quo (minimumValuationPosition p H d
      (smithMatrixCells A (smithStateField state 1)) (smithStateField state 1 * smithStateField state 1)) d)
      (smithStateField state 1) ≐ rem a w
    ipra_congr (rem (quo (minimumValuationPosition (var 0) (var 1) (var 2)
      (smithMatrixCells (var 3) (var 4)) (var 4 * var 4)) (var 2)) (var 4) : PTm 5)
      with [.eqRefl p, .eqRefl H, .eqRefl d, .eqRefl A, hw]

/-- Read the actual next basis as the computed left transform followed
by the same ordered row deletion, with width explicitly exposed. -/
theorem smith_next_basis_readback (P C p H A n U t : PTm k) :
    let state := smithElimination P C p H A n U t
    let B := smithBasisPrefix P C p H A n U t
    let M := smithStateField state 0
    let w := smithStateField state 1
    let m := pred w
    let d := width P
    let a := quo (minimumValuationPosition p H d (smithMatrixCells M (succ m)) (succ m * succ m)) d
    let r := quo a (succ m)
    let c := rem a (succ m)
    let L := smithRowMatrix P C M r c (succ m)
    (Γ ⊢[PRAAx] w ≐ succ m) →
    (Γ ⊢[PRAAx] smithBasisPrefix P C p H A n U (succ t) ≐
      deleteBasisRow (residueMatrixProductRect P C L B (succ m) n) m n r) := by
  intro state B M w m d a r c L hw
  have ord := smith_pivot_ordinals_at_width P p H state (succ m) hw
  refine (smith_basis_prefix_succ P C p H A n U t).eqTrans ?_
  change Γ ⊢[PRAAx] deleteBasisRow
    (residueMatrixProductRect P C
      (smithRowMatrix P C M (smithBasisPivotRow P p H state) (smithBasisPivotColumn P p H state) w) B w n)
    m n (smithBasisPivotRow P p H state) ≐ deleteBasisRow (residueMatrixProductRect P C L B (succ m) n) m n r
  unfold L
  ipra_congr (deleteBasisRow (residueMatrixProductRect (var 0) (var 1)
      (smithRowMatrix (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)) (var 6) (var 5) (var 7))
    (var 8) (var 7) (var 3) : PTm 9)
    with [.eqRefl P, .eqRefl C, .eqRefl M, ord.andE₁, ord.andE₂, hw, .eqRefl B, .eqRefl n, .eqRefl m]
    using [smithRowMatrix, subst_pivotMatrix, subst_sourceColumn,
      ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ]

/-- Read the next original source address from exactly the previous
slot selected by ordered deletion. -/
theorem smith_next_column_readback (P C p H A n U t j : PTm k) :
    let state := smithElimination P C p H A n U t
    let M := smithStateField state 0
    let w := smithStateField state 1
    let m := pred w
    let d := width P
    let a := quo (minimumValuationPosition p H d (smithMatrixCells M (succ m)) (succ m * succ m)) d
    let c := rem a (succ m)
    (Γ ⊢[PRAAx] w ≐ succ m) →
    (Γ ⊢[PRAAx] lt j m) →
    (Γ ⊢[PRAAx] entry (smithColumnPrefix P C p H A n U (succ t)) j ≐
      entry (smithColumnPrefix P C p H A n U t) (slot c j)) := by
  intro state M w m d a c hw live
  let cols := smithColumnPrefix P C p H A n U t
  have ord := smith_pivot_ordinals_at_width P p H state (succ m) hw
  have slotEq : Γ ⊢[PRAAx] slot (smithBasisPivotColumn P p H state) j ≐ slot c j := by
    ipra_congr (slot (var 0) (var 1) : PTm 2) with [ord.andE₂, .eqRefl j]
  exact (entry_congr (smith_column_prefix_succ P C p H A n U t) (.eqRefl j)).eqTrans
    ((smith_column_advance_at P p H state cols j live).eqTrans (entry_congr (.eqRefl cols) slotEq))

/-- The actual next matrix is the ordered residual of the same source shear. -/
theorem smith_next_matrix_readback (P C p H A n U t : PTm k) :
    let state := smithElimination P C p H A n U t
    let M := smithStateField state 0
    let m := pred (smithStateField state 1)
    let d := width P
    let a := quo (minimumValuationPosition p H d (smithMatrixCells M (succ m)) (succ m * succ m)) d
    let r := quo a (succ m)
    let c := rem a (succ m)
    let R := orderedResidueMinor (smithCrossClear P C M r c (succ m)) m r c
    Γ ⊢[PRAAx] smithStateField (smithElimination P C p H A n U (succ t)) 0 ≐ R := by
  intro state M m d a r c R
  have step := smith_elimination_succ (Γ := Γ) P C p H A n U t
  let next := smithAdvance P C p H M m (smithStateField state 2) (smithStateField state 3)
  have read : Γ ⊢[PRAAx] smithStateField next 0 ≐ R := by
    unfold next smithAdvance
    exact smith_state_field_at R m _ _ 0
  refine (?_ : Γ ⊢[PRAAx] smithStateField (smithElimination P C p H A n U (succ t)) 0 ≐ smithStateField next 0).eqTrans read
  ipra_congr (smithStateField (var 0) 0 : PTm 1) with [step] using [subst_smithStateField]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithNextSourceReadback
