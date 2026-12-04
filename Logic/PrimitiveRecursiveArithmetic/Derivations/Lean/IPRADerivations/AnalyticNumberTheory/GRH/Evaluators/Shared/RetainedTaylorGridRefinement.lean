import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorHornerRefinement
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.RightGridVertexTranslation
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedReportScaleTerms

/-!
# Precision refinement at the actual retained report grid vertices
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorGridRefinement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GeneratedExponentTables (block count)
open OneSidedReportScaleTerms (reportHT reportJT)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open QuadraticRightBoxGrid (centeredVertex)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RetainedTaylorHornerRefinement (tableAt scheduled_evaluation_refinement)
open NonprincipalTaylorCoefficientCauchy (cauchyBudget)
open NonprincipalExponentTaylorTable (scheduledTable)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (distanceBounded)
open GaussianCoefficientNameBounds (unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Refining the coefficients at a fixed report horizon preserves the
original grid value to the stated dyadic accuracy at every live index. -/
theorem report_vertex_refinement (q b y k t v S i j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hk : Γ ⊢[PRAAx] le (phasePrecisionFloor v) k)
    (ht : Γ ⊢[PRAAx] le (coefficientPrecisionFor q (reportJT q y) k) t)
    (hS : Γ ⊢[PRAAx] le one S) (hi : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*reportHT y*S)) :
    let T := entry (block q) b
    let J := reportJT q y
    let z := centeredVertex J S (reportHT y) i j
    Γ ⊢[PRAAx] distanceBounded (evaluate (tableAt q b J k t) z)
      (evaluate (scheduledTable (sndT T) q (fstT T) J k) z) cauchyBudget (unit v) := by
  let H := reportHT y
  let J := reportJT q y
  have hH : Γ ⊢[PRAAx] le H J := le_trans (le_add_right H (num 10)) (le_add_right _ _)
  exact scheduled_evaluation_refinement q b J k t v (centeredVertex J S H i j) hq hb hk ht
    (RightGridVertexTranslation.centered_vertex_bounded J S H i j hS hH hi hj)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorGridRefinement
