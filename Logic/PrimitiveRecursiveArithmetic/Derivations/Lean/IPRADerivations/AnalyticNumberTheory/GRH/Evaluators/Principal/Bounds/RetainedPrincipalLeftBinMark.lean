import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinChartProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftComputedBinMask
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftOriginalChargeBudget

/-! The original weighted left-mark search for the actual principal split. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalLeftBinMark

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSplit (roots subst_roots)
open RetainedHorizontalReportCharge (denominator upperNumerator)
open RetainedHorizontalWideChart (binCenter)
open RetainedLeftBinChartProduct (principal_native_count)
open RetainedLeftBinDiskCount (binCount subst_binCount)
open RetainedLeftBinMask (mask data dataTable subst_dataTable radiusTableInRange data_at binary_mask selected_radius)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftComputedBinMask (radiusTable radius_table_in_range)
open RetainedLeftMarkAggregate (findMark)
open RetainedLeftOriginalChargeBudget (nativeCountCaps find_mark_of_native_count_caps)
open RetainedLeftWeightedScore (reportScoreBody reportScoreData reportBudget)
open RetainedRectangleRootSelection (leftNumerator meshDenominator)
open RetainedSelectedMeshSchedule (reportLeftDivisions reportHeightDivisions safetyDenominator)
open RetainedVerticalContourClearance (realGuard)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_report_stage {m : ℕ} (σ : Fin n → PTm m) (q J L : PTm n) :
    Syn.subst σ (reportSplitStage q J L) = reportSplitStage (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ L) := by
  simp only [reportSplitStage,prescribedStage,PTm.subst_pred,
    PrincipalRightGridFormula.samplingPrecisionT,QuarticTaylorBudgets.subst_strictBinaryLength,
    PrincipalTaylorPrescribedAcceptance.subst_resolutionT,PTm.subst_add,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

/-- The actual principal roots used by the prescribed weighted search. -/
def principalRoots (q J L : PTm n) : PTm n := roots q J (reportSplitStage q J L)

ipra_subst principalRoots [subst_roots, subst_report_stage]

/-- Every radius from the original candidate list supplies the native
count inequality at the corresponding bin of the actual split. -/
theorem principal_native_caps (q J L A : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (ha : Γ ⊢[PRAAx] radiusTableInRange J (principalRoots q J L) A) :
    Γ ⊢[PRAAx] nativeCountCaps mask q J (principalRoots q J L) (dataTable J (principalRoots q J L) A top) := by
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let j : PTm (n+1) := var 0
  let Δ := lt j (succ (s J)) :: Γ.map Fm.shift
  let R := principalRoots (s q) (s J) (s L)
  let a := entry (s A) j
  let c := binCenter (s J) j top
  have hj : Δ ⊢[PRAAx] lt j (succ (s J)) := Prf.hyp0
  have h8 : Δ ⊢[PRAAx] le (num 8) (s L) := by
    simpa only [s,Δ,Syn.shift,PTm.subst_num] using (Order.shift_le hL).wk
  have hr : Δ ⊢[PRAAx] le a (length R) := by
    simpa only [radiusTableInRange,Δ,s,j,a,R,Syn.shift,subst_principalRoots] using ha.allOpen.wk.impE hj
  have count := principal_native_count mask (s q) (s J) j (s L) (data R c a) top
    (Order.le_of_lt_succ hj) (Order.shift_one_le hq).wk h8 (binary_mask R c a) (selected_radius R c a hr)
  have e := data_at (s J) R (s A) j top hj
  have eq : Δ ⊢[PRAAx] binCount mask R (entry (dataTable (s J) R (s A) top) j) ≐ binCount mask R (data R c a) := by
    ipra_congr (binCount mask (var 0) (var 1) : PTm 2)
      with [.eqRefl R,e] using [subst_binCount,c,a]
  have paid := le_congr (congrMul (.eqRefl _) eq.eqSymm) (.eqRefl _) count
  simpa only [Δ,s,j,R,Syn.shift,subst_dataTable,subst_principalRoots,binCount] using paid

/-- The original mesh search on the two signed bin packets returns one
mark with both the clearance guard and the weighted score. -/
theorem principal_left_mark (q J H L y h AT AB : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hAT : Γ ⊢[PRAAx] radiusTableInRange J (principalRoots q J L) AT)
    (hAB : Γ ⊢[PRAAx] radiusTableInRange J (principalRoots q J L) AB) :
    let R := principalRoots q J L
    let N := reportLeftDivisions R J y h
    let A := reportScoreBody mask chargeBody
    let x := reportScoreData J H R N chargeDenominator q (dataTable J R AT true) (dataTable J R AB false)
    let B := reportBudget chargeBody J H R q
    let a := findMark A x J R N B
    Γ ⊢[PRAAx] le a N ⋏ (realGuard R J (leftNumerator N (reportHeightDivisions R) a)
      (meshDenominator N (reportHeightDivisions R)) one (safetyDenominator R) ⋏ le (inst2 A a x) B) :=
  find_mark_of_native_count_caps mask q J H (principalRoots q J L) y h
    (dataTable J (principalRoots q J L) AT true) (dataTable J (principalRoots q J L) AB false) hq
    (principal_native_caps q J L AT true hq hL hAT) (principal_native_caps q J L AB false hq hL hAB)

/-- The original principal left search is paid with the computed radius
choices at the actual signed bin centers. -/
theorem computed_principal_left_mark (q J H L y h : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    let R := principalRoots q J L
    let N := reportLeftDivisions R J y h
    let A := reportScoreBody mask chargeBody
    let pTop := dataTable J R (radiusTable J R true) true
    let pBot := dataTable J R (radiusTable J R false) false
    let x := reportScoreData J H R N chargeDenominator q pTop pBot
    let B := reportBudget chargeBody J H R q
    let a := findMark A x J R N B
    Γ ⊢[PRAAx] le a N ⋏ (realGuard R J (leftNumerator N (reportHeightDivisions R) a)
      (meshDenominator N (reportHeightDivisions R)) one (safetyDenominator R) ⋏ le (inst2 A a x) B) := by
  let R := principalRoots q J L
  exact principal_left_mark q J H L y h (radiusTable J R true) (radiusTable J R false) hq hL
    (radius_table_in_range J R true) (radius_table_in_range J R false)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalLeftBinMark
