import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithGuards
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithGlobalLaplace

/-! The bounded Smith iteration runs the same checked packed pivot
and ordered deletion at each smaller width. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithElimination

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueMinorSign (residueSignBit)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor subst_orderedResidueMinor)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthSmithClearing (smithCrossClear subst_smithCrossClear)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells subst_smithMatrixCells smithMatrixMinimum subst_smithMatrixMinimum)
open HeckeColengthSourceMinimum (minimumValuationPosition subst_minimumValuationPosition)

set_option autoImplicit false
set_option maxHeartbeats 720000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- A running matrix, its current width, the total pivot exponent, and
the signed product of the original, unnormalized pivot cells. -/
def smithState (A n e V : PTm k) : PTm k := pairVector 3 ![A,n,e,V]
ipra_subst smithState [pairVector, subst_pairT]

/-- Read the exact packed elimination data. -/
def smithStateField (state : PTm k) (i : Fin 4) : PTm k := pairVectorField 3 state i

theorem subst_smithStateField {n : ℕ} (σ : Fin k → PTm n) (state : PTm k) (i : Fin 4) :
    Syn.subst σ (smithStateField state i) = smithStateField (Syn.subst σ state) i :=
  subst_pairVectorField σ 3 state i

theorem smith_state_field_at (A n e V : PTm k) (i : Fin 4) :
    Γ ⊢[PRAAx] smithStateField (smithState A n e V) i ≐ ![A,n,e,V] i :=
  pairVectorField_eq 3 ![A,n,e,V] (.eqRefl _) i

private def inputData (P C p H A n U : PTm k) : PTm k := pairVector 6 ![P,C,p,H,A,n,U]
ipra_subst inputData [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 7) : PTm k := pairVectorField 6 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 7) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 6 x i

private theorem field_at (P C p H A n U : PTm k) (i : Fin 7) :
    Γ ⊢[PRAAx] field (inputData P C p H A n U) i ≐ ![P,C,p,H,A,n,U] i :=
  pairVectorField_eq 6 ![P,C,p,H,A,n,U] (.eqRefl _) i

private def pivotPosition (p H d A n : PTm k) : PTm k :=
  quo (minimumValuationPosition p H d (smithMatrixCells A n) (n*n)) d
ipra_subst pivotPosition [subst_ap2, subst_minimumValuationPosition, subst_smithMatrixCells, PTm.subst_mul]

private def pivotSign (Q r c : PTm k) : PTm k := residueSignBit Q (par (r+c))
ipra_subst pivotSign [HeckeColengthResidueMinorSign.subst_residueSignBit, subst_ap1, PTm.subst_add]

/-- Compute one actual elimination step on a matrix of width `succ m`. -/
def smithAdvance (P C p H A m e V : PTm k) : PTm k :=
  let n := succ m
  let Q := modulus P
  let d := width P
  let T := productTable P C
  let s := pivotPosition p H d A n
  let r := quo s n
  let c := rem s n
  let X := smithCrossClear P C A r c n
  let R := orderedResidueMinor X m r c
  let signed := scalarVector Q d (pivotSign Q r c) (cell A r c)
  smithState R m (e+smithMatrixMinimum p H d A n) (productVector Q T d V signed)

ipra_subst smithAdvance [subst_smithState, subst_pivotPosition, subst_smithCrossClear, subst_orderedResidueMinor,
  subst_scalarVector, subst_pivotSign, subst_cell, subst_productVector, subst_smithMatrixMinimum, subst_productTable,
  modulus, width, subst_fstT, subst_sndT, quo, rem, subst_ap2, ConciseIPRA.PTm.subst_succ, PTm.subst_add]

private def prefixBase : PTm 1 := smithState (field (var 0) 4) (field (var 0) 5) zero (field (var 0) 6)
private def prefixStep : PTm 3 :=
  let data := var 2
  let state := var 1
  smithAdvance (field data 0) (field data 1) (field data 2) (field data 3)
    (smithStateField state 0) (pred (smithStateField state 1)) (smithStateField state 2) (smithStateField state 3)

/-- Iterate a bounded number of live elimination steps. `H` is the
precision exponent, and the initial `U` is the packed residue unit. -/
def smithElimination (P C p H A n U N : PTm k) : PTm k :=
  ap2 (rec2 prefixBase prefixStep) N (inputData P C p H A n U)

ipra_subst smithElimination [subst_ap2, subst_inputData]

/-- The literal recurrence starts with the input matrix and unit. -/
theorem smith_elimination_zero (P C p H A n U : PTm k) :
    Γ ⊢[PRAAx] smithElimination P C p H A n U zero ≐ smithState A n zero U := by
  refine (rec2_zero prefixBase prefixStep (inputData P C p H A n U)).eqTrans ?_
  simp only [prefixBase, subst_smithState, subst_field, Syn.subst_var, Matrix.cons_val_zero,
    ConciseIPRA.PTm.subst_zero]
  ipra_congr (smithState (var 0) (var 1) zero (var 2) : PTm 3)
    with [field_at P C p H A n U 4, field_at P C p H A n U 5, field_at P C p H A n U 6]

/-- The bounded iteration takes one step on the previous computed
matrix, exponent total and signed pivot product. -/
theorem smith_elimination_succ (P C p H A n U N : PTm k) :
    let state := smithElimination P C p H A n U N
    Γ ⊢[PRAAx] smithElimination P C p H A n U (succ N) ≐ smithAdvance P C p H
      (smithStateField state 0) (pred (smithStateField state 1)) (smithStateField state 2) (smithStateField state 3) := by
  intro state
  refine (rec2_succ prefixBase prefixStep N (inputData P C p H A n U)).eqTrans ?_
  simp only [prefixStep, subst_smithAdvance, subst_field, subst_smithStateField, PTm.subst_pred,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let x := inputData P C p H A n U
  let A' := smithStateField state 0
  let m := pred (smithStateField state 1)
  let e := smithStateField state 2
  let V := smithStateField state 3
  change Γ ⊢[PRAAx] smithAdvance (field x 0) (field x 1) (field x 2) (field x 3) A' m e V ≐
    smithAdvance P C p H A' m e V
  ipra_congr (smithAdvance (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [field_at P C p H A n U 0, field_at P C p H A n U 1, field_at P C p H A n U 2,
      field_at P C p H A n U 3, .eqRefl A', .eqRefl m, .eqRefl e, .eqRefl V]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithElimination
