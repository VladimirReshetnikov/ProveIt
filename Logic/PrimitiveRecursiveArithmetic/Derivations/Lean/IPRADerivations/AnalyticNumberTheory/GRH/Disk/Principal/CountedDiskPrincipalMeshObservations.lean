import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalMeshBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalGridCertificate

/-! Object proofs of paid rational observations at eligible nodes
suffice for the literal principal certificate bit. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalMeshObservations

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalClearanceGrid
  (certificate certificate_bit mesh reportCertificateBit subst_clearanceDenominator)
open CountedDiskPrincipalGridCertificate (leftCertificateBit leftVertexSyntax)
open CountedDiskPrincipalMeshBudget (meshExponent node_lower_of_observation)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSquareGrid (grid)
open PrincipalTaylorSplit (source)
open CountedGridResolutionTerm (resolutionT)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalRightGridFormula (denominatorT)
open RightGridAcceptance (verify_grid_syntax)
open RightGridVertexMargin (activeVertexContext liftGrid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact uniform row premise for a witness observer at the
unchanged mesh. The two hypotheses provide its lower norm and its
distance to the original scheduled source at the same query. -/
theorem report_bit_of_observations (q J L S H i j : PTm n) (v : PTm (n+1))
    (hL : Γ ⊢[PRAAx] le one L) :
    let s (x : PTm n) := Syn.shift x
    let K := succ (reportSplitStage q J L)
    let D := clearanceDenominator q J L
    let M := mesh q J K D
    let B := unit (separationPrecision L)
    let C := source q J K
    let c := vertexCenter J S H j
    let z := vertexQuery S i
    let xs := grid one (s M)
    let u := entry xs (var 0)
    let Δ := distanceBounded (s z) u (s M+s B) (s B*s M) ::
      bounded u one one :: lt (var 0) (length xs) :: Γ.map Fm.shift
    (Δ ⊢[PRAAx] lower v one (unit (meshExponent (s q) (s J) (s L)))) →
    (Δ ⊢[PRAAx] distanceBounded v (evaluate (s C) (chartPoint (s c) u)) one (s D)) →
    (Γ ⊢[PRAAx] reportCertificateBit q J L S H i j ≐ one) := by
  intro s K D M B C c z xs u Δ floor err
  have cert : Γ ⊢[PRAAx] certificate C c z M B D := by
    refine .allI (.impI (.impI (.impI ?_)))
    have paid : Δ ⊢[PRAAx] le one (s L) := by
      simpa only [s,Fm.shift,Syn.shift,subst_le,one,ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero] using hL.shift.wk.wk.wk
    have eqD : s D = clearanceDenominator (s q) (s J) (s L) := by
      simp only [s,D,Syn.shift,subst_clearanceDenominator]
    change Δ ⊢[PRAAx] lower (evaluate (s C) (chartPoint (s c) u)) (num 3) (s D)
    rw [eqD] at err ⊢
    exact node_lower_of_observation (s q) (s J) (s L) v _ paid floor err
  exact (certificate_bit C c z M B D).iffMpr cert

/-- Close the literal report-wide scan from one derivation at its
symbolic active left vertex. Use `report_bit_of_observations` there
with the same witness term at every eligible node. -/
theorem left_bit_of_rows (q N y : PTm n) :
    let J := reportJT q y
    let L := reportLT N
    let H := J+num 8
    let D := resolutionT q L H
    let q' := liftGrid q
    let J' := liftGrid J
    let L' := liftGrid L
    let H' := J'+num 8
    let D' := resolutionT q' L' H'
    let S := denominatorT q' L' H' D'
    let Δ := lt (var 1) (two*S) :: activeVertexContext q L H D Γ
    (Δ ⊢[PRAAx] reportCertificateBit q' J' L' S H' (var 1) (var 0) ≐ one) →
    (Γ ⊢[PRAAx] leftCertificateBit q N y ≐ one) := by
  intro J L H D q' J' L' H' D' S Δ node
  exact (verify_grid_syntax q L H D (leftVertexSyntax q J L)).iffMpr
    (.allI (.allI (.impI (.impI (.impI (.impI node))))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalMeshObservations
