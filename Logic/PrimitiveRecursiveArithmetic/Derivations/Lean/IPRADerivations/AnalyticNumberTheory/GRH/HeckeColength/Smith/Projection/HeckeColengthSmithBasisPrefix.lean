import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithBasisAction
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithEliminationWidth
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixIdentity

/-! Compute the left projection rows on the original ambient basis
along the same bounded pivot elimination, retaining the column width. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBasisPrefix

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot subst_slot)
open HeckeColengthPackedMinor (width)
open HeckeColengthPivotMatrix (pivotMatrix subst_pivotMatrix sourceColumn subst_sourceColumn)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect)
open HeckeColengthSmithElimination (smithElimination subst_smithElimination smithStateField subst_smithStateField)
open HeckeColengthSmithEliminationWidth (smith_elimination_width)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells subst_smithMatrixCells smith_matrix_minimum_position)
open HeckeColengthSmithRowMatrix (smithRowMatrix)
open HeckeColengthSourceMinimum (minimumValuationPosition subst_minimumValuationPosition)

set_option autoImplicit false
set_option maxHeartbeats 830000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def dropBody : PTm 3 :=
  cell (fstT (var 2)) (slot (sndT (var 2)) (var 0)) (var 1)

/-- Delete one active row while retaining every original ambient column. -/
def deleteBasisRow (B m n r : PTm k) : PTm k := table dropBody m n (pairT B r)
ipra_subst deleteBasisRow [subst_table, subst_pairT]

/-- The surviving basis row keeps the same ordered address as the
corresponding surviving source row. -/
theorem delete_basis_row_at (B m n r i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] cell (deleteBasisRow B m n r) i j ≐ cell B (slot r i) j := by
  refine (table_lookup dropBody m n (pairT B r) i j hi hj).eqTrans ?_
  simp only [dropBody, subst_cell, subst_slot, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ipra_congr (cell (var 0) (slot (var 1) (var 2)) (var 3) : PTm 4)
    with [fst_pair B r, snd_pair B r, .eqRefl i, .eqRefl j]

private def localPosition (P p H state : PTm k) : PTm k :=
  let M := smithStateField state 0
  let n := smithStateField state 1
  let d := width P
  quo (minimumValuationPosition p H d (smithMatrixCells M n) (n*n)) d
ipra_subst localPosition [subst_smithStateField, subst_smithMatrixCells, subst_minimumValuationPosition,
  width, subst_fstT, subst_sndT, quo, subst_ap2, PTm.subst_mul]

/-- The row used by the exact same minimum calculation. -/
def smithBasisPivotRow (P p H state : PTm k) : PTm k :=
  quo (localPosition P p H state) (smithStateField state 1)
ipra_subst smithBasisPivotRow [subst_localPosition, subst_smithStateField, quo, subst_ap2]

/-- The source column used by the same computed minimum. -/
def smithBasisPivotColumn (P p H state : PTm k) : PTm k :=
  rem (localPosition P p H state) (smithStateField state 1)
ipra_subst smithBasisPivotColumn [subst_localPosition, subst_smithStateField, rem, subst_ap2]

/-- Apply the actual current Smith row coefficient matrix to the active
projection basis, with the full initial ambient column width. -/
def smithBasisTransform (P C p H n state B : PTm k) : PTm k :=
  let M := smithStateField state 0
  let w := smithStateField state 1
  let r := smithBasisPivotRow P p H state
  let c := smithBasisPivotColumn P p H state
  residueMatrixProductRect P C (smithRowMatrix P C M r c w) B w n
ipra_subst smithBasisTransform [subst_residueMatrixProductRect, smithRowMatrix, subst_pivotMatrix,
  subst_sourceColumn, subst_smithStateField, subst_smithBasisPivotRow, subst_smithBasisPivotColumn,
  ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- Keep the basis rows belonging to the actual next active source matrix. -/
def smithBasisAdvance (P C p H n state B : PTm k) : PTm k :=
  deleteBasisRow (smithBasisTransform P C p H n state B) (pred (smithStateField state 1)) n
    (smithBasisPivotRow P p H state)
ipra_subst smithBasisAdvance [subst_deleteBasisRow, subst_smithBasisTransform,
  subst_smithStateField, subst_smithBasisPivotRow, PTm.subst_pred]

private def inputData (P C p H A n U : PTm k) : PTm k := pairVector 6 ![P,C,p,H,A,n,U]
ipra_subst inputData [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 7) : PTm k := pairVectorField 6 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 7) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 6 x i

private theorem field_at (P C p H A n U : PTm k) (i : Fin 7) :
    Γ ⊢[PRAAx] field (inputData P C p H A n U) i ≐ ![P,C,p,H,A,n,U] i :=
  pairVectorField_eq 6 ![P,C,p,H,A,n,U] (.eqRefl _) i

private def prefixBase : PTm 1 := residueIdentity (field (var 0) 0) (field (var 0) 5)

private def prefixStep : PTm 3 :=
  let z := var 2
  let P := field z 0
  let C := field z 1
  let p := field z 2
  let H := field z 3
  let n := field z 5
  let state := smithElimination P C p H (field z 4) n (field z 6) (var 0)
  smithBasisAdvance P C p H n state (var 1)

/-- Compute the remaining active projection rows through a bounded
prefix, starting on the exact original coordinate basis. -/
def smithBasisPrefix (P C p H A n U N : PTm k) : PTm k :=
  ap2 (rec2 prefixBase prefixStep) N (inputData P C p H A n U)
ipra_subst smithBasisPrefix [subst_ap2, subst_inputData]

theorem smith_basis_prefix_zero (P C p H A n U : PTm k) :
    Γ ⊢[PRAAx] smithBasisPrefix P C p H A n U zero ≐ residueIdentity P n := by
  refine (rec2_zero prefixBase prefixStep (inputData P C p H A n U)).eqTrans ?_
  simp only [prefixBase, subst_residueIdentity, subst_field, Syn.subst_var, Matrix.cons_val_zero]
  ipra_congr (residueIdentity (var 0) (var 1) : PTm 2)
    with [field_at P C p H A n U 0, field_at P C p H A n U 5]

theorem smith_basis_prefix_succ (P C p H A n U i : PTm k) :
    Γ ⊢[PRAAx] smithBasisPrefix P C p H A n U (succ i) ≐
      smithBasisAdvance P C p H n (smithElimination P C p H A n U i) (smithBasisPrefix P C p H A n U i) := by
  refine (rec2_succ prefixBase prefixStep i (inputData P C p H A n U)).eqTrans ?_
  simp only [prefixStep, subst_smithBasisAdvance, subst_smithElimination, subst_field, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let z := inputData P C p H A n U
  let B := smithBasisPrefix P C p H A n U i
  change Γ ⊢[PRAAx] smithBasisAdvance (field z 0) (field z 1) (field z 2) (field z 3) (field z 5)
    (smithElimination (field z 0) (field z 1) (field z 2) (field z 3) (field z 4) (field z 5) (field z 6) i) B ≐
      smithBasisAdvance P C p H n (smithElimination P C p H A n U i) B
  ipra_congr (smithBasisAdvance (var 0) (var 1) (var 2) (var 3) (var 5)
    (smithElimination (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)) (var 8) : PTm 9)
    with [field_at P C p H A n U 0, field_at P C p H A n U 1, field_at P C p H A n U 2,
      field_at P C p H A n U 3, field_at P C p H A n U 4, field_at P C p H A n U 5,
      field_at P C p H A n U 6, .eqRefl i, .eqRefl B]

/-- The finalized projection row at the same computed pivot ordinal. -/
def smithEmittedBasisRow (P C p H A n U i : PTm k) : PTm k :=
  let state := smithElimination P C p H A n U i
  let B := smithBasisPrefix P C p H A n U i
  entry (smithBasisTransform P C p H n state B) (smithBasisPivotRow P p H state)
ipra_subst smithEmittedBasisRow [subst_entry, subst_smithBasisTransform, subst_smithBasisPivotRow,
  subst_smithElimination, subst_smithBasisPrefix]

private def rowsBody : PTm 2 :=
  let z := var 1
  smithEmittedBasisRow (field z 0) (field z 1) (field z 2) (field z 3) (field z 4) (field z 5) (field z 6) (var 0)

/-- The computed square left projection basis in the emitted pivot order. -/
def smithEmittedBasis (P C p H A n U : PTm k) : PTm k :=
  sequence rowsBody n (inputData P C p H A n U)
ipra_subst smithEmittedBasis [subst_sequence, subst_inputData]

/-- Read the actual computed projection row at its original stage. -/
theorem smith_emitted_basis_at (P C p H A n U i : PTm k) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] entry (smithEmittedBasis P C p H A n U) i ≐ smithEmittedBasisRow P C p H A n U i := by
  refine (sequence_decode rowsBody hi).eqTrans ?_
  simp only [rowsBody, inst2, subst_smithEmittedBasisRow, subst_field, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ipra_congr (smithEmittedBasisRow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [field_at P C p H A n U 0, field_at P C p H A n U 1, field_at P C p H A n U 2,
      field_at P C p H A n U 3, field_at P C p H A n U 4, field_at P C p H A n U 5,
      field_at P C p H A n U 6, .eqRefl i]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBasisPrefix
