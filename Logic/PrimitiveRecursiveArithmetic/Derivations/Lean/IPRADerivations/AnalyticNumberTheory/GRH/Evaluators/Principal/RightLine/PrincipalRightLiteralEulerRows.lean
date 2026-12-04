import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelGridMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightLiteralEuler
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourValueTransfer

/-! The finite principal Euler model on the exact original contour rows and weights. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightLiteralEulerRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence)
open ChangedLevelGridMesh (subst_centeredVertex)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalReciprocal (reciprocal)
open PrincipalPoleContourGuards (pole subst_pole)
open PrincipalRightEulerRectangular (eulerHead originalProduct)
open PrincipalRightRealWeightDifference (weightFloor subst_weightFloor)
open PrincipalTaylorCommonRowError (subst_rawHead)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedEulerCutoffClock (cutoffClock subst_cutoffClock)
open RetainedRightContourRootSum (rowCount subst_rowCount)
open RetainedRightContourValueTransfer (weightedWindow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst PrincipalRightEulerRectangular.eulerHead [GaussianRationalFiniteSum.sum,PrincipalRightEulerCutoff.subst_data]
ipra_subst PrincipalRightEulerRectangular.originalProduct [subst_eulerHead,subst_rawHead]

/-- The exact two-query comparison model, on one original height row. -/
def modelValue (q J C S H X p j : PTm n) : PTm n :=
  let z := centeredVertex J S H (two*S) j
  let w := centeredVertex J S H (succ (two*S)) j
  let K := cutoffClock X (weightFloor p one S) p j (S*H) S
  qmul (reciprocal (evaluate C z))
    (qmul (qsub w (pole J)) (qnegative (originalProduct q p K p j (S*H) S X)))

ipra_subst modelValue [subst_centeredVertex,subst_pole,subst_originalProduct,subst_cutoffClock,subst_weightFloor,
  one,two,PTm.subst_succ,PTm.subst_zero]

private def field (i : Fin 7) (x : PTm n) : PTm n := at1 (projections 7 i) x

private theorem subst_field {m : ℕ} (i : Fin 7) (σ : Fin n → PTm m) (x : PTm n) :
    Syn.subst σ (field i x) = field i (Syn.subst σ x) := at1_subst _ _ _

private def rowBody : PTm 2 :=
  let x := var 1
  modelValue (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x) (field 6 x) (var 0)

def modelRows (q J C S H X p : PTm n) : PTm n :=
  sequence rowBody (rowCount S H) (pack ![q,J,C,S,H,X,p])

@[simp] theorem subst_modelRows {m : ℕ} (σ : Fin n → PTm m) (q J C S H X p : PTm n) :
    Syn.subst σ (modelRows q J C S H X p) =
      modelRows (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ C)
        (Syn.subst σ S) (Syn.subst σ H) (Syn.subst σ X) (Syn.subst σ p) := by
  simp only [modelRows,subst_sequence,subst_rowCount,subst_pack]
  apply congrArg (fun x => sequence rowBody (rowCount (Syn.subst σ S) (Syn.subst σ H)) (pack x))
  funext i
  fin_cases i <;> rfl

theorem model_row_at (q J C S H X p j : PTm n) (hj : Γ ⊢[PRAAx] lt j (rowCount S H)) :
    Γ ⊢[PRAAx] entry (modelRows q J C S H X p) j ≐ modelValue q J C S H X p j := by
  let xs : Fin 7 → PTm n := ![q,J,C,S,H,X,p]
  let x := pack xs
  have get (k : Fin 7) : Γ ⊢[PRAAx] field k x ≐ xs k := projections_pack xs k
  refine (sequence_decode rowBody hj).eqTrans ?_
  change Γ ⊢[PRAAx] inst2 rowBody j x ≐ _
  simp only [rowBody,inst2,subst_modelValue,subst_field,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (modelValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [get 0,get 1,get 2,get 3,get 4,get 5,get 6,.eqRefl j] using [xs]

/-- Keep the original contour window and weights in the model fold. -/
def modelWindow (K y h q J L S H U X p : PTm n) : PTm n :=
  let C := source q J (succ (reportSplitStage q J L))
  weightedWindow K y h S H U (modelRows q J C S H X p)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightLiteralEulerRows
