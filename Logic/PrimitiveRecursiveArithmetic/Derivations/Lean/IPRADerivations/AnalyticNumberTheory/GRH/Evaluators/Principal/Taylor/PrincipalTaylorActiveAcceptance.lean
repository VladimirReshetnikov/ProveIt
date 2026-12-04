import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorActiveAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorPrescribedAcceptance
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.ReportGridAcceptance

/-! Sufficient raw norms for the original principal grid bit at its
literal sampling stage, using the acceptance-scale comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorActiveAcceptance

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation lower_to_cleared)
open GaussianRationalMetric (distanceBounded)
open GeneratedVertexNormSamples (principalValue)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalRightGridFormula (denominatorT samplingPrecisionT)
open PrincipalTaylorActiveAgreement (sample scorer_vertex)
open PrincipalTaylorPrescribedAcceptance (principal_accepts_of_vertices vertex_of_lower)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open QuadraticRightBoxGrid (centeredVertex)
open RightGridVertexMargin (activeVertexContext liftGrid)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem principal_lower (r t D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (href : Γ ⊢[PRAAx] lower r (num 23) (num 16*D))
    (herr : Γ ⊢[PRAAx] distanceBounded r t (num 7) (num 16*D)) :
    Γ ⊢[PRAAx] lower t one D := by
  let B := num 16*D
  let E := rawDen t
  let T := rawGaussian t
  have pos : Γ ⊢[PRAAx] le one (num 16 : PTm n) := Common.one_le_succ (num 15)
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ pos hD
  have first : Γ ⊢[PRAAx] lower r (num 16+num 7) B :=
    lower_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) href
  have ht := GaussianRationalLowerWithError.lower_after_error r t (num 16) (num 7) B
    (Common.one_le_succ (num 6)) hB first herr
  have clear := lower_to_cleared t T E (num 16) B (raw_den_positive t) hB (raw_represents t) ht
  have hSq := Common.one_le_mul _ _ pos pos
  have scaled : Γ ⊢[PRAAx] le ((num 16*num 16)*(one*one*(E*E))) ((num 16*num 16)*(D*D*normSq T)) :=
    le_congr (by ipra_ring) (by unfold B; ipra_ring) clear
  exact lower_from_representation t T E one D (raw_den_positive t) hD (raw_represents t)
    (Common.mul_cancel_le hSq scaled)

/-- A raw radius of twenty-three sixteenths of the scorer threshold gives
the margin for the unchanged principal vertex guard. -/
theorem principal_vertex (r q J D S H i j : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (href : Γ ⊢[PRAAx] lower r (num 23) (num 16*D))
    (herr : Γ ⊢[PRAAx] distanceBounded r (principalValue q J (samplingPrecisionT D) (centeredVertex J S H i j))
      (num 7) (num 16*D)) :
    Γ ⊢[PRAAx] PrincipalRightRationalGrid.vertexGuard q J (samplingPrecisionT D) D S H i j :=
  vertex_of_lower q J D S H i j (principal_lower _ _ D hD href herr)

/-- An exact sufficient premise for the original principal scorer, with
its actual generated mesh and original counted resolution. -/
def prescribedMargins (q J L : PTm n) (Γ : List (Fm PTm n)) : Prop :=
  let H := J+num 8
  let D := resolutionT q L H
  let Δ := activeVertexContext q L H D Γ
  let q' := liftGrid q
  let J' := liftGrid J
  let L' := liftGrid L
  let H' := J'+num 8
  let D' := resolutionT q' L' H'
  let S := denominatorT q' L' H' D'
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  let z := centeredVertex J' S H' i j
  Δ ⊢[PRAAx] lower (sample q' J' L' i S j (S*H') S z) (num 23) (num 16*D')

theorem principal_accepts (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (href : prescribedMargins q J L Γ) :
    let H := J+num 8
    Γ ⊢[PRAAx] RightGridAcceptance.principalBit q J L H (resolutionT q L H) ≐ one := by
  refine principal_accepts_of_vertices q J L hq hL ?_
  intro H D Δ q' J' L' H' D' S i j qpos Lbig left right top
  have comparison := scorer_vertex q' J' L' i j qpos Lbig left right top
  have hD' : Δ ⊢[PRAAx] le one D' := unit_positive _
  exact principal_vertex _ q' J' D' S H' i j hD' href comparison

/-- A sufficient margin at every active vertex certifies the principal
bit of the original report. -/
theorem report_accepts (q N y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (href : prescribedMargins q (reportJT q y) (reportLT N) Γ) :
    Γ ⊢[PRAAx] ReportGridAcceptance.principalAt q N y ≐ one :=
  principal_accepts q (reportJT q y) (reportLT N) hq (report_length_paid N hN) href

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorActiveAcceptance
