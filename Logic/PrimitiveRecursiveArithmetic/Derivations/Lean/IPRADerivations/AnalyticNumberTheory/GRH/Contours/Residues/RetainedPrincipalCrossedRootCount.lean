import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootBinMask
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinChartProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalScheduledRootResidual

/-! The original selected principal root table pays the sharp residue-side bin count. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalCrossedRootCount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalSplitCenter (report_split_success)
open GaussianTaylorSplitCore (status returned_status)
open PrincipalScheduledRootResidual (principal_roots_canonical)
open RetainedHorizontalChartProduct (chartLeading)
open RetainedHorizontalPrincipalChart (principalBinChart bin_center_lower)
open RetainedHorizontalReportCharge (denominator upperNumerator chargeArgument)
open RetainedHorizontalWideChart (binCenter)
open RetainedLeftBinChartProduct (bin_split_product)
open RetainedLeftBinDiskCount (binCount)
open RetainedLeftBinDiskFactorization (full_chart_count_power_at_radius)
open RetainedCrossedRootBinMask (mask data assigned_binary assigned_tight_radius)
open RetainedDiskCountCharge (tight_disk_count_le_upper_charge)
open RetainedInteriorRootSquare (strictInterior)
open RetainedRectangleRootSelection (crossingBit)
open RetainedPrincipalCircleCap (actual_bin_circle_cap)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- In one original signed height bin, the crossed principal roots are
counted with multiplicity by the actual crossing and floor mask. -/
theorem principal_crossed_root_count (q J L S X U j : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (hj : Γ ⊢[PRAAx] le j J) :
    let k := reportSplitStage q J L
    let R := PrincipalTaylorSplit.roots q J k
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶
      (crossingBit (s J) (s S) (s X) (s U) (entry (s R) i) ≐ one ⟶
        strictInterior (s J) (s S) (s X) (s U) (entry (s R) i)))) →
    (Γ ⊢[PRAAx] le (denominator q j (num 16)*binCount (mask top) R (data J S X U R j))
      (num 14*upperNumerator q j (num 16))) := by
  intro k R s i strict
  let C := PrincipalTaylorSplit.source q J (succ k)
  let B := QuadraticTaylorSplit.horizon q J (succ k)
  let T := QuadraticTaylorSplit.splitStage q J k
  let P := principalBinChart q J j k top
  let d := data J S X U R j
  let count := binCount (mask top) R d
  have hs : Γ ⊢[PRAAx] status C B ≐ one :=
    (returned_status C B T).eqSymm.eqTrans (report_split_success q J L hq hL)
  have power : Γ ⊢[PRAAx] le (pw (num 14) count) (chargeArgument q j*pw (num 13) count) :=
    full_chart_count_power_at_radius (mask top) q j R d (binCenter J j top) P (chartLeading C B T)
      (num 13) (num 14) (Common.one_le_succ (num 13))
      (assigned_binary J S X U R j top)
      (assigned_tight_radius J S X U R j top hS hX hU (principal_roots_canonical q J L hq hL) strict)
      (bin_split_product C B T J j top hs) (actual_bin_circle_cap q J j L top hj hq hL)
      (bin_center_lower q J j L top hj hq hL)
  exact tight_disk_count_le_upper_charge q j count hq power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalCrossedRootCount
