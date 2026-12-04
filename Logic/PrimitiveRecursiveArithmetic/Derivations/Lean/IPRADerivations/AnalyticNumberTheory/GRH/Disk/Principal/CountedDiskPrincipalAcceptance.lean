import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalUniformBoundary
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawRightStripReport

/-! # The original principal acceptance report from its left root clearance -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalAcceptance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalLowerBounds (lower)
open CountedDiskRationalBlaschkeProduct (rootGuard)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskPrincipalSelectedFactors (selectedRoots)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalActualRemainder (actual_raw_margin)
open CountedDiskPrincipalUniformBoundary (circle_cap)
open CountedGridResolutionTerm (resolutionT)
open OneSidedReportScaleTerms (reportJT reportLT subst_reportJT subst_reportLT)
open PrincipalRightGridFormula (denominatorT denominator_positive)
open PrincipalRawRightStripReport (scorer_margin)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open PrincipalTaylorPrescribedAcceptance (principal_accepts_of_vertices)
open PrincipalTaylorActiveAcceptance (principal_vertex)
open PrincipalTaylorActiveAgreement (sample scorer_vertex)
open QuadraticRightBoxGrid (centeredVertex)
open RightGridVertexMargin (activeVertexContext liftGrid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The remaining condition is the prescribed separation from the actual
selected roots, on the original two-coordinate left vertex context. -/
def leftRootClearance (q N y : PTm n) (Γ : List (Fm PTm n)) : Prop :=
  let J := reportJT q y
  let L := reportLT N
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
  let t := reportSplitStage q' J' L'
  let c := vertexCenter J' S H' j
  let R := selectedRoots q' J' t c
  (lt i (two*S) :: Δ) ⊢[PRAAx] rootGuard R (length R) (vertexQuery S i) (unit (separationPrecision L'))

/-- On the left mesh the counted remainder and its unit-circle cap supply
the original scorer margin; on the closed right strip the existing bound applies. -/
theorem report_accepts_of_root_clearance (q N y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hclear : leftRootClearance q N y Γ) :
    Γ ⊢[PRAAx] ReportGridAcceptance.principalAt q N y ≐ one := by
  refine principal_accepts_of_vertices q (reportJT q y) (reportLT N) hq (report_length_paid N hN) ?_
  intro H D Δ q' J' L' H' D' S i j qpos Lbig left right top
  let z := centeredVertex J' S H' i j
  let Δ' := lt i (two*S) :: Δ
  have J_eq : reportJT q' (liftGrid y) = J' := by
    simp only [q',J',liftGrid,Syn.shift,subst_reportJT]
  have L_eq : reportLT (liftGrid N) = L' := by
    simp only [L',liftGrid,Syn.shift,subst_reportLT]
  have leftMargin : Δ' ⊢[PRAAx] lower (sample q' J' L' i S j (S*H') S z) (num 23) (num 16*D') := by
    have bigN : Δ' ⊢[PRAAx] le (num 100) (liftGrid N) := by
      simpa only [Δ',Δ,activeVertexContext,liftGrid,Fm.shift,Syn.shift,subst_le,PTm.subst_num]
        using hN.shift.shift.wk.wk.wk.wk
    have bigY : Δ' ⊢[PRAAx] le (num 100) (liftGrid y) := by
      simpa only [Δ',Δ,activeVertexContext,liftGrid,Fm.shift,Syn.shift,subst_le,PTm.subst_num]
        using hy.shift.shift.wk.wk.wk.wk
    have hS : Δ' ⊢[PRAAx] le one S :=
      denominator_positive q' L' H' D' qpos.wk
        (le_trans (Common.one_le_succ (num 7)) Lbig.wk) (unit_positive _)
    have jtop : Δ' ⊢[PRAAx] le j (two*(H'*S)) :=
      le_congr (.eqRefl _) (mul_assoc two H' S) top.wk
    have cap := circle_cap q' J' L' S j qpos.wk Lbig.wk hS jtop
    have margin := actual_raw_margin q' (liftGrid N) (liftGrid y) i j qpos.wk bigN bigY
    dsimp only at margin
    rw [J_eq,L_eq] at margin
    exact margin left.wk (le_trans (le_succ_self i)
      (Prf.hyp0 : Δ' ⊢[PRAAx] lt i (two*S))) top.wk hclear cap
  have both : Δ ⊢[PRAAx] lower (sample q' J' L' i S j (S*H') S z) (num 23) (num 16*D') :=
    (lt_or_le i (two*S)).orE leftMargin (scorer_margin q' J' L' i j qpos.wk Lbig.wk Prf.hyp0)
  exact principal_vertex _ q' J' D' S H' i j (unit_positive _) both
    (scorer_vertex q' J' L' i j qpos Lbig left right top)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalAcceptance
