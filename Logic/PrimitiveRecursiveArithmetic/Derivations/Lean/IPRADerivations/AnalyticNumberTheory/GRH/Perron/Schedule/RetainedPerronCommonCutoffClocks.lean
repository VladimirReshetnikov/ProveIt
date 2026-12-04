import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronScalarClosureTransfer
import IPRADerivations.Foundations.FiniteQueryDemand
import IPRADerivations.Foundations.BoundedSyntax

/-! Compute a common physical closure refinement and full-turn precision
for both original cutoffs and every positive Euler row. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronCommonCutoffClocks

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack)
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.FiniteQueryDemand (finiteMaximum finiteMaximum_at subst_finiteMaximum)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open RetainedKernelNumeratorPolynomial (mesh degreeCount)
open RetainedPerronNumeratorPolynomial (numeratorBuffer)
open RetainedPerronOuterSideCaps (outerSideRadius)
open RetainedPerronClosureTolerance (closureRefinementFloor)
open RetainedPerronWindingSchedule (turnClock subst_rationalRefinementFloor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cutoff (y h : PTm n) (upper : Bool) : PTm n := if upper then y+h else y

private def sourceBuffer (p B N G M H : PTm n) : PTm n :=
  let V := outerSideRadius M H
  numeratorBuffer (mesh p G V) (degreeCount p G V) B N

def meshDemandAtHeight (p B N G J M S₀ U H T : PTm n) (left : Bool) : PTm n :=
  let K := degreeCount p G (outerSideRadius M H)
  let d := pred (pred K+pred K)
  closureRefinementFloor (sourceBuffer p B N G M H) d J M S₀ U H T left

def meshDemand (p B N G J M S₀ H T : PTm n) (left : Bool) : PTm n :=
  meshDemandAtHeight p B N G J M S₀ (S₀*M) H T left

def turnDemand (p B N G M H T : PTm n) : PTm n :=
  turnClock (sourceBuffer p B N G M H) T

private def cutoffMeshDemand (p B N G J M S₀ H T : PTm n) : PTm n :=
  maximum (meshDemand p B N G J M S₀ H T false) (meshDemand p B N G J M S₀ H T true)

private def rowMeshDemand (N p y h G J M S₀ H T : PTm n) : PTm n :=
  maximum (cutoffMeshDemand p y N G J M S₀ H T) (cutoffMeshDemand p (y+h) N G J M S₀ H T)

private def rowTurnDemand (N p y h G M H T : PTm n) : PTm n :=
  maximum (turnDemand p y N G M H T) (turnDemand p (y+h) N G M H T)

private def rowData (p y h G J M S₀ H T : PTm n) : PTm n := pack ![p,y,h,G,J,M,S₀,H,T]

private def rowBody {d : ℕ} (f : PTm (d+1)) : PTm 2 :=
  Syn.subst (Fin.cons (succ (var 0)) (fun i => at1 (projections d i) (var 1))) f

private def meshTemplate : PTm 10 :=
  rowMeshDemand (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9)

private def turnTemplate : PTm 10 :=
  rowTurnDemand (var 0) (var 1) (var 2) (var 3) (var 4) (var 6) (var 8) (var 9)

/-- The largest original closure demand over both cutoffs, both signs
of closure, and all coefficient indices from 1 through X. -/
def commonRefinementBudget (p y h G J M S₀ H T X : PTm n) : PTm n :=
  finiteMaximum (rowBody meshTemplate) X (rowData p y h G J M S₀ H T)

/-- The largest original full-turn demand on the same coefficient range. -/
def commonTurnPrecision (p y h G J M S₀ H T X : PTm n) : PTm n :=
  finiteMaximum (rowBody turnTemplate) X (rowData p y h G J M S₀ H T)

theorem subst_cutoff {m : ℕ} (σ : Fin n → PTm m) (y h : PTm n) (upper : Bool) :
    Syn.subst σ (cutoff y h upper) = cutoff (Syn.subst σ y) (Syn.subst σ h) upper := by
  cases upper <;> simp only [cutoff,Bool.false_eq_true,if_true,if_false,PTm.subst_add]
ipra_subst rowData [LeanProofs.IPRA.Foundations.BoundedSyntax.subst_pack]
ipra_subst commonRefinementBudget
ipra_subst commonTurnPrecision

private theorem row_body_at {d : ℕ} (f : PTm (d+1)) (i : PTm n) (xs : Fin d → PTm n) :
    Γ ⊢[PRAAx] inst2 (rowBody f) i (pack xs) ≐ Syn.subst (Fin.cons (succ i) xs) f := by
  simp only [rowBody,inst2,Syn.subst_subst]
  refine Prf.eqCongr f (fun k => ?_)
  cases k using Fin.cases with
  | zero => exact .eqRefl _
  | succ k =>
      simpa only [Fin.cons_succ,at1_subst,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
        using projections_pack (Γ := Γ) xs k

private theorem mesh_body_at (p y h G J M S₀ H T i : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowBody meshTemplate) i (rowData p y h G J M S₀ H T) ≐
      rowMeshDemand (succ i) p y h G J M S₀ H T :=
  (row_body_at (Γ := Γ) meshTemplate i ![p,y,h,G,J,M,S₀,H,T]).eqTrans (by
    simp [meshTemplate, rowMeshDemand, cutoffMeshDemand, meshDemand, meshDemandAtHeight, sourceBuffer, maximum,
      closureRefinementFloor, subst_rationalRefinementFloor, RetainedPolynomialContourFold.meshFloor,
      RetainedPerronRegularChartBuffer.chartRegularBuffer, RetainedPerronRegularChartBuffer.physicalShift,
      RetainedPerronTwoPoleAlgebra.regularBuffer, RetainedPerronRationalWinding.chartDilation,
      RetainedPerronWindingGeometry.closingScale]
    exact .eqRefl _)

private theorem turn_body_at (p y h G J M S₀ H T i : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowBody turnTemplate) i (rowData p y h G J M S₀ H T) ≐
      rowTurnDemand (succ i) p y h G M H T :=
  (row_body_at (Γ := Γ) turnTemplate i ![p,y,h,G,J,M,S₀,H,T]).eqTrans (by
    simp [turnTemplate, rowTurnDemand, turnDemand, sourceBuffer, maximum,
      RetainedPerronWindingSchedule.residueCap, RetainedPerronWindingSchedule.turnClock,
      RetainedSignedGaussianResidual.integerCap]
    exact .eqRefl _)

/-- At either actual cutoff and either closure orientation, the
computed common refinement and turn precision pay the exact row. -/
theorem payments_at (p y h G J M S₀ H T X i : PTm n) (upper left : Bool)
    (hi : Γ ⊢[PRAAx] lt i X) :
    let B := cutoff y h upper
    let N := succ i
    Γ ⊢[PRAAx]
      le (meshDemand p B N G J M S₀ H T left) (commonRefinementBudget p y h G J M S₀ H T X) ⋏
        le (turnDemand p B N G M H T) (commonTurnPrecision p y h G J M S₀ H T X) := by
  have rowMesh := le_congr (mesh_body_at p y h G J M S₀ H T i) (.eqRefl _)
    (finiteMaximum_at (rowBody meshTemplate) hi)
  have rowTurn := le_congr (turn_body_at p y h G J M S₀ H T i) (.eqRefl _)
    (finiteMaximum_at (rowBody turnTemplate) hi)
  have sign : Γ ⊢[PRAAx] le (meshDemand p (cutoff y h upper) (succ i) G J M S₀ H T left)
      (cutoffMeshDemand p (cutoff y h upper) (succ i) G J M S₀ H T) := by
    cases left
    · exact maximum_left _ _
    · exact maximum_right _ _
  cases upper
  · exact .andI (le_trans sign (le_trans (maximum_left _ _) rowMesh))
      (le_trans (maximum_left _ _) rowTurn)
  · exact .andI (le_trans sign (le_trans (maximum_right _ _) rowMesh))
      (le_trans (maximum_right _ _) rowTurn)

theorem common_refinement_budget_positive (p y h G J M S₀ H T X : PTm n)
    (hX : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le one (commonRefinementBudget p y h G J M S₀ H T X) := by
  have paid := payments_at p y h G J M S₀ H T X zero false false hX
  have floor : Γ ⊢[PRAAx] le one (meshDemand p y one G J M S₀ H T false) := by
    unfold meshDemand meshDemandAtHeight closureRefinementFloor
    exact le_trans (Common.one_le_succ _) (le_add_right _ _)
  exact le_trans floor paid.andE₁

private def cutoffDemandAtHeight (p B N G J M S₀ U H T : PTm n) : PTm n :=
  maximum (meshDemandAtHeight p B N G J M S₀ U H T false)
    (meshDemandAtHeight p B N G J M S₀ U H T true)

private def rowDemandAtHeight (N p y h G J M S₀ U H T : PTm n) : PTm n :=
  maximum (cutoffDemandAtHeight p y N G J M S₀ U H T)
    (cutoffDemandAtHeight p (y+h) N G J M S₀ U H T)

private def rowDataAtHeight (p y h G J M S₀ U H T : PTm n) : PTm n :=
  pack ![p,y,h,G,J,M,S₀,U,H,T]

private def meshTemplateAtHeight : PTm 11 :=
  rowDemandAtHeight (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
    (var 6) (var 7) (var 8) (var 9) (var 10)

/-- Compute the common mesh budget with the literal marked height
numerator U. The turn demand does not depend on U. -/
def commonRefinementBudgetAtHeight (p y h G J M S₀ U H T X : PTm n) : PTm n :=
  finiteMaximum (rowBody meshTemplateAtHeight) X (rowDataAtHeight p y h G J M S₀ U H T)

ipra_subst rowDataAtHeight [LeanProofs.IPRA.Foundations.BoundedSyntax.subst_pack]
ipra_subst commonRefinementBudgetAtHeight

private theorem mesh_body_at_height (p y h G J M S₀ U H T i : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowBody meshTemplateAtHeight) i (rowDataAtHeight p y h G J M S₀ U H T) ≐
      rowDemandAtHeight (succ i) p y h G J M S₀ U H T :=
  (row_body_at (Γ := Γ) meshTemplateAtHeight i ![p,y,h,G,J,M,S₀,U,H,T]).eqTrans (by
    simp [meshTemplateAtHeight, rowDemandAtHeight, cutoffDemandAtHeight, meshDemandAtHeight,
      sourceBuffer, maximum, closureRefinementFloor, subst_rationalRefinementFloor,
      RetainedPolynomialContourFold.meshFloor, RetainedPerronRegularChartBuffer.chartRegularBuffer,
      RetainedPerronRegularChartBuffer.physicalShift, RetainedPerronTwoPoleAlgebra.regularBuffer,
      RetainedPerronRationalWinding.chartDilation, RetainedPerronWindingGeometry.closingScale]
    exact .eqRefl _)

/-- Pay the refinement and turn floors on either side of either cutoff
at the exact marked rational height. -/
theorem payments_at_height (p y h G J M S₀ U H T X i : PTm n) (upper left : Bool)
    (hi : Γ ⊢[PRAAx] lt i X) :
    let B := cutoff y h upper
    let N := succ i
    Γ ⊢[PRAAx]
      le (meshDemandAtHeight p B N G J M S₀ U H T left) (commonRefinementBudgetAtHeight p y h G J M S₀ U H T X) ⋏
        le (turnDemand p B N G M H T) (commonTurnPrecision p y h G J M S₀ H T X) := by
  have height := le_congr (mesh_body_at_height p y h G J M S₀ U H T i) (.eqRefl _)
    (finiteMaximum_at (rowBody meshTemplateAtHeight) hi)
  have turn := (payments_at p y h G J M S₀ H T X i upper left hi).andE₂
  have orientation : Γ ⊢[PRAAx] le (meshDemandAtHeight p (cutoff y h upper) (succ i) G J M S₀ U H T left)
      (cutoffDemandAtHeight p (cutoff y h upper) (succ i) G J M S₀ U H T) := by
    cases left
    · exact maximum_left _ _
    · exact maximum_right _ _
  cases upper
  · exact .andI (le_trans orientation (le_trans (maximum_left _ _) height)) turn
  · exact .andI (le_trans orientation (le_trans (maximum_right _ _) height)) turn

theorem common_refinement_budget_at_height_positive (p y h G J M S₀ U H T X : PTm n)
    (hX : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le one (commonRefinementBudgetAtHeight p y h G J M S₀ U H T X) := by
  have paid := payments_at_height p y h G J M S₀ U H T X zero false false hX
  have floor : Γ ⊢[PRAAx] le one (meshDemandAtHeight p y one G J M S₀ U H T false) := by
    unfold meshDemandAtHeight closureRefinementFloor
    exact le_trans (Common.one_le_succ _) (le_add_right _ _)
  exact le_trans floor paid.andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronCommonCutoffClocks
