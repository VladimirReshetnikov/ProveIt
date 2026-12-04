import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalBoundaryPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalRootSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorSplitValueError

/-! Exact iPRA transfer of a quantitative lower bound on the literal
stored source to the original returned principal reference. -/

set_option autoImplicit false
set_option maxHeartbeats 120000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalSourceClearance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalBoundaryPhase (chart_query_anchor)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSelectedFactors (selectedRoots)
open CountedDiskPrincipalRootSeparation (selected_reference_zero report_nearby_query)
open CountedDiskPrincipalSplitChart (reference source_value reference_value reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalLowerBounds (lower lower_congr norm_positive)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalRootLogDerivative (nonzero_of_norm_positive)
open GeneratedVertexNormSamples (principalValue)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSplit (status)
open PrincipalTaylorSplitValueError (scheduled_inner_error)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clearanceDenominator (q J L : PTm n) : PTm n :=
  unit (two*succ (reportSplitStage q J L))

theorem reference_inner_error (q J L c r : PTm n)
    (hs : Γ ⊢[PRAAx] status q J (reportSplitStage q J L) ≐ one)
    (hchart : Γ ⊢[PRAAx] bounded (chartPoint c r) (anchor J) one) :
    Γ ⊢[PRAAx] distanceBounded
      (principalValue q J (prescribedStage q J L) (chartPoint c r))
      (evaluate (reference q J (reportSplitStage q J L) c) r)
      one (clearanceDenominator q J L) := by
  let t := reportSplitStage q J L
  let z := chartPoint c r
  exact distance_congr (source_value q J L z) (reference_value q J t c r hs).eqSymm
    (.eqRefl _) (.eqRefl _) (scheduled_inner_error q J t z hs hchart)

theorem reference_nonzero_of_source_lower (q J L c r : PTm n)
    (hs : Γ ⊢[PRAAx] status q J (reportSplitStage q J L) ≐ one)
    (hchart : Γ ⊢[PRAAx] bounded (chartPoint c r) (anchor J) one)
    (hl : Γ ⊢[PRAAx] lower (principalValue q J (prescribedStage q J L) (chartPoint c r))
      two (clearanceDenominator q J L)) :
    Γ ⊢[PRAAx] neg (evaluate (reference q J (reportSplitStage q J L) c) r ≐ qzero) := by
  let d := clearanceDenominator q J L
  have hd : Γ ⊢[PRAAx] le one d := unit_positive _
  have dist := reference_inner_error q J L c r hs hchart
  have out := lower_after_error _ _ one one d (le_refl one) hd
    (lower_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) hl) dist
  exact nonzero_of_norm_positive _ (norm_positive _ _ _ (le_refl one) hd out)

/-- At a literal selected root entry, a paid lower bound on the
original stored source excludes proximity to the original left vertex. -/
theorem selected_entry_clear (q J L S H i j k : PTm n)
    (hL : Γ ⊢[PRAAx] le one L) (hS : Γ ⊢[PRAAx] le one S)
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (two*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hs : Γ ⊢[PRAAx] status q J (reportSplitStage q J L) ≐ one) :
    let t := reportSplitStage q J L
    let c := vertexCenter J S H j
    let R := selectedRoots q J t c
    let r := entry R k
    (Γ ⊢[PRAAx] lt k (length R)) →
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) r one (unit (separationPrecision L)) ⟶
      lower (principalValue q J (prescribedStage q J L) (chartPoint c r)) two (clearanceDenominator q J L)) →
    (Γ ⊢[PRAAx] lower (GaussianRationalMetric.qsub (vertexQuery S i) r) one (unit (separationPrecision L))) := by
  intro t c R r hk hmargin
  let z := GaussianRationalMetric.qsub (vertexQuery S i) r
  let B := unit (separationPrecision L)
  let near := distanceBounded (vertexQuery S i) r one B
  refine (RationalArgmin.total (GaussianRationalMetric.squaredTolerance one B)
    (GaussianRationalMetric.qnormSq z)).orE Prf.hyp0 ?_
  have hn : (near :: Γ) ⊢[PRAAx] near := Prf.hyp0
  have disk := (report_nearby_query J S H i j L r hL.wk hS.wk hl.wk hr.wk hn).andE₁
  have pass := reference_nonzero_of_source_lower q J L c r hs.wk
    (chart_query_anchor J S H j r hS.wk hH.wk hj.wk disk) (hmargin.wk.impE hn)
  have root := selected_reference_zero (Γ := near :: Γ) q J t c k hs.wk hk.wk
  exact .botE _ (pass.impE root)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalSourceClearance
