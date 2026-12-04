import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftAssignedBinChart
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalLogDerivativeKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinLogSlopes

/-! The actual refined left query in the unit disk selected at its
original signed bin. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinNormalizedQuery

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalMetric (bounded qsub)
open RetainedCenteredRadiusMark (radiusMarkAt subst_radiusMarkAt)
open RetainedLeftBinLogSlopes (displacementAt subst_displacementAt)
open RetainedHorizontalLogDerivativeKernel (scale_query_bound)
open RetainedHorizontalWideChart (binCenter)
open RetainedLeftAssignedBinChart (actual_left_query_in_bin_chart)
open RetainedLeftContourFold (queryRows)
open RetainedLeftReportCellTransport (reportIndex)
open RetainedRectangleRootSelection (heightNumerator leftNumerator meshDenominator)
open RetainedSelectedMeshSchedule (reportHeightDivisions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def normalizedQueryAt (c R p : PTm n) : PTm n := displacementAt p R (radiusMarkAt c R) c
ipra_subst normalizedQueryAt [subst_displacementAt,subst_radiusMarkAt]

theorem query_bound_at (c R p : PTm n) (h : Γ ⊢[PRAAx] bounded (qsub p c) (num 233) (num 128)) :
    Γ ⊢[PRAAx] bounded (normalizedQueryAt c R p) (num 19) (num 20) :=
  scale_query_bound R (radiusMarkAt c R) (qsub p c) h

/-- The actual left row, transported to its assigned original signed
bin and selected radius, lies in the disk used by the derivative kernel. -/
theorem actual_left_normalized_query (J R N a b A j : PTm n) (top : Bool)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a N)
    (hj : Γ ⊢[PRAAx] lt j (two*(A*heightNumerator J N (reportHeightDivisions R) b)))
    (side : let U := A*heightNumerator J N (reportHeightDivisions R) b
      Γ ⊢[PRAAx] if top then le U j else le j U) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let t := quo (reportIndex F j U top) Q
    Γ ⊢[PRAAx] bounded
      (normalizedQueryAt (binCenter J t top) R (entry (queryRows J S L U) j)) (num 19) (num 20) := by
  intro Q F S L U t
  exact query_bound_at (binCenter J t top) R (entry (queryRows J S L U) j)
    (actual_left_query_in_bin_chart J R N a b A j top hA hN ha hj side)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinNormalizedQuery
