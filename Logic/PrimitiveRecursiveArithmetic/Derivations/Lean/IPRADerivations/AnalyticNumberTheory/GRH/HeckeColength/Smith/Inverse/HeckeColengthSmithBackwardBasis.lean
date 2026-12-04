import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Inverse.HeckeColengthSmithBasisInsertion
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Inverse.HeckeColengthSmithInverseProduct

/-! The primitive recursive backward coefficient program starts with
no active rows. It picks the emitted row by its original stage, puts
it back at that stage's pivot, and applies the actual inverse row matrix. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBackwardBasis

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthPackedMinor (width)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect)
open HeckeColengthSmithBasisInsertion (insertBasisRow subst_insertBasisRow)
open HeckeColengthSmithElimination (smithElimination subst_smithElimination smithStateField subst_smithStateField)
open HeckeColengthSmithEliminationWidth (smith_elimination_width)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells subst_smithMatrixCells)
open HeckeColengthSmithRowInverse (smithRowInverseMatrix subst_smithRowInverseMatrix)
open HeckeColengthSourceMinimum (minimumValuationPosition subst_minimumValuationPosition)

set_option autoImplicit false
set_option maxHeartbeats 790000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Act on the emitted-row coefficients one stage backwards. The
new row is the identity selector for the emitted pivot of that stage. -/
def smithBasisRetreat (P C p H A n U t K : PTm k) : PTm k :=
  let state := smithElimination P C p H A n U t
  let M := smithStateField state 0
  let m := pred (smithStateField state 1)
  let w := succ m
  let d := width P
  let a := quo (minimumValuationPosition p H d (smithMatrixCells M w) (w*w)) d
  let r := quo a w
  let c := rem a w
  let Q := smithRowInverseMatrix P C M r c w
  let select := entry (residueIdentity P n) t
  residueMatrixProductRect P C Q (insertBasisRow K select m r) w n

ipra_subst smithBasisRetreat [subst_smithElimination, subst_smithStateField, PTm.subst_pred,
  subst_smithRowInverseMatrix, subst_smithMatrixCells, subst_minimumValuationPosition, subst_residueMatrixProductRect,
  subst_insertBasisRow, subst_residueIdentity, width, subst_fstT, subst_sndT, subst_entry,
  quo, rem, subst_ap2, PTm.subst_mul, ConciseIPRA.PTm.subst_succ]

private def inputData (P C p H A n U : PTm k) : PTm k := pairVector 6 ![P,C,p,H,A,n,U]
ipra_subst inputData [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 7) : PTm k := pairVectorField 6 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 7) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 6 x i

private theorem field_at (P C p H A n U : PTm k) (i : Fin 7) :
    Γ ⊢[PRAAx] field (inputData P C p H A n U) i ≐ ![P,C,p,H,A,n,U] i :=
  pairVectorField_eq 6 ![P,C,p,H,A,n,U] (.eqRefl _) i

private def backwardBase : PTm 1 := zero

private def backwardStep : PTm 3 :=
  let x := var 2
  let n := field x 5
  let t := monus n (succ (var 0))
  smithBasisRetreat (field x 0) (field x 1) (field x 2) (field x 3) (field x 4) n (field x 6) t (var 1)

/-- The coefficient matrix of the backward program after the specified
number of stages, in the original emitted row order. -/
def smithBasisBackward (P C p H A n U s : PTm k) : PTm k :=
  ap2 (rec2 backwardBase backwardStep) s (inputData P C p H A n U)

ipra_subst smithBasisBackward [subst_ap2, subst_inputData]

theorem smith_basis_backward_zero (P C p H A n U : PTm k) :
    Γ ⊢[PRAAx] smithBasisBackward P C p H A n U zero ≐ zero := by
  simpa only [smithBasisBackward, backwardBase, ConciseIPRA.PTm.subst_zero] using
    rec2_zero (Γ := Γ) backwardBase backwardStep (inputData P C p H A n U)

/-- The actual backward computation advances using the original
forward stage determined by its bounded reverse clock. -/
theorem smith_basis_backward_succ (P C p H A n U s : PTm k) :
    Γ ⊢[PRAAx] smithBasisBackward P C p H A n U (succ s) ≐
      smithBasisRetreat P C p H A n U (monus n (succ s)) (smithBasisBackward P C p H A n U s) := by
  refine (rec2_succ backwardBase backwardStep s (inputData P C p H A n U)).eqTrans ?_
  simp only [backwardStep, subst_smithBasisRetreat, subst_field, PTm.subst_monus, ConciseIPRA.PTm.subst_succ,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let x := inputData P C p H A n U
  let K := smithBasisBackward P C p H A n U s
  change Γ ⊢[PRAAx] smithBasisRetreat (field x 0) (field x 1) (field x 2) (field x 3) (field x 4)
      (field x 5) (field x 6) (monus (field x 5) (succ s)) K ≐ smithBasisRetreat P C p H A n U (monus n (succ s)) K
  ipra_congr (smithBasisRetreat (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (monus (var 5) (succ (var 7))) (var 8) : PTm 9)
    with [field_at P C p H A n U 0, field_at P C p H A n U 1, field_at P C p H A n U 2,
      field_at P C p H A n U 3, field_at P C p H A n U 4, field_at P C p H A n U 5,
      field_at P C p H A n U 6, .eqRefl s, .eqRefl K]

/-- At each live reverse step, the selected original forward stage
has one more surviving row than the previous backward coefficient table. -/
theorem smith_basis_backward_clock (P C p H A n U s : PTm k)
    (live : Γ ⊢[PRAAx] lt s n) :
    let t := monus n (succ s)
    Γ ⊢[PRAAx] lt t n ⋏ succ t ≐ monus n s ⋏
      smithStateField (smithElimination P C p H A n U t) 1 ≐ succ s :=
  .andI (Common.monus_succ_lt n s live)
    (.andI (Common.monus_succ_of_lt live).eqSymm
      ((smith_elimination_width P C p H A n U (monus n (succ s))).eqTrans (Common.monus_monus_of_le live)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBackwardBasis
