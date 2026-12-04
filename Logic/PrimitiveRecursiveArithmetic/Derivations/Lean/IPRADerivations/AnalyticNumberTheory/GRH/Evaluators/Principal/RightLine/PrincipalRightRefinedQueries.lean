import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelGridMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRawDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightScheduledQuotient

/-! Read the same original right vertex using a separately refined real step. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRefinedQueries

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelGridMesh (centered_vertex_scale subst_centeredVertex)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (qsub)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalTranslation (evaluate_congr)
open GaussianTaylorSplitLogDerivative (logDerivative)
open PrincipalPoleContourGuards (pole)
open PrincipalRightRawDifference (adjacent_increment)
open PrincipalRightScheduledQuotient (scheduledPrincipalRow)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem original_vertex_at_refinement (J S H j m : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hm : Γ ⊢[PRAAx] le one m) :
    let T := S*m
    Γ ⊢[PRAAx] centeredVertex J S H (two*S) j ≐ centeredVertex J T H (two*T) (j*m) := by
  intro T
  have column : Γ ⊢[PRAAx] centeredVertex J T H ((two*S)*m) (j*m) ≐ centeredVertex J T H (two*T) (j*m) := by
    ipra_congr (centeredVertex (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl J,.eqRefl T,.eqRefl H,(by dsimp only [T]; ipra_ring),.eqRefl (j*m)]
      using [subst_centeredVertex]
  exact (centered_vertex_scale J S H (two*S) j m hS hm).eqTrans column

/-- A finer real step leaves the original physical ordinate, height,
base evaluation, and pole-corrected Taylor row unchanged. -/
theorem refined_queries (q J L S H j m : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hm : Γ ⊢[PRAAx] le one m)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) :
    let T := S*m
    let z := centeredVertex J S H (two*S) j
    let z' := centeredVertex J T H (two*T) (j*m)
    let w := centeredVertex J T H (succ (two*T)) (j*m)
    let C := source q J (succ (reportSplitStage q J L))
    Γ ⊢[PRAAx] le one T ⋏ le (j*m) (two*(T*H)) ⋏
      (qsub w z ≐ radiusPoint one T) ⋏ (evaluate C z ≐ evaluate C z') ⋏
      (scheduledPrincipalRow q J L z ≐ scheduledPrincipalRow q J L z') := by
  intro T z z' w C
  have hT := positive_product S m hS hm
  have hj' : Γ ⊢[PRAAx] le (j*m) (two*(T*H)) :=
    le_congr (.eqRefl _) (by dsimp only [T]; ipra_ring) (mul_le_mul_right m hj)
  have same := original_vertex_at_refinement J S H j m hS hm
  have increment := (qsub_congr (.eqRefl w) same).eqTrans (adjacent_increment J T H (two*T) (j*m) hT)
  have logEq : Γ ⊢[PRAAx] logDerivative C z ≐ logDerivative C z' := by
    ipra_congr (logDerivative (var 0) (var 1) : PTm 2) with [.eqRefl C,same] using [logDerivative]
  have poleEq : Γ ⊢[PRAAx] reciprocal (qsub z (pole J)) ≐ reciprocal (qsub z' (pole J)) := by
    ipra_congr (reciprocal (qsub (var 0) (var 1)) : PTm 2) with [same,.eqRefl (pole J)]
  exact .andI hT (.andI hj' (.andI increment (.andI (evaluate_congr (.eqRefl C) same) (qsub_congr logEq poleEq))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRefinedQueries
