import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskSourceCap
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskLogDerivativeCap
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedPrincipalCircleCap
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedNonprincipalCircleCap

/-! The original principal and nonprincipal chart bounds discharge the
marked affine logarithm boundary charge. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskScorerCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (canonical evaluate subst_canonical)
open GaussianRationalMetric (bounded qnormSq subst_bounded subst_qnormSq)
open GaussianRationalReciprocal (bound_congr)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianBalancedRadiusSyntax (unit)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GeneratedExponentTables (block count subst_block)
open QuadraticTaylorSplit (horizon splitStage)
open RetainedHorizontalSelectedDiskSourceCap (chargeExponent subst_chargeExponent affine_bound_at)
open RetainedHorizontalSelectedDiskLogDerivativeCap (affineBoundaryCap)
open RetainedHorizontalSelectedDiskChart (wideQuery computed_wide_query_bound)
open RetainedHorizontalSelectedDiskLogTable (affineProduct)
open RetainedRadiusMark (radiusMark)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalSplitCenter (report_split_success)
open GaussianTaylorSplitCore (status returned_status)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scorerCap (q J : PTm n) : PTm n := num 200*q*(J+num 8)*(J+num 8)
ipra_subst scorerCap

private theorem scorer_cap_large (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 3) (scorerCap q J) := by
  have hJ : Γ ⊢[PRAAx] le one (J+num 8) :=
    le_trans (Common.one_le_succ (num 7)) (le_add_left (num 8) J)
  have h : Γ ⊢[PRAAx] le one (q*((J+num 8)*(J+num 8))) :=
    Common.one_le_mul _ _ hq (Common.one_le_mul _ _ hJ hJ)
  exact le_trans (le_of_eq_add (d := num 197) (by ipra_ring))
    (le_congr (Common.mul_one_right _) (by unfold scorerCap; ipra_ring) (mul_le_mul_left (num 200) h))

theorem principal_budget_exact (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] one+(two+monus (RetainedPrincipalCircleBudget.circleCap q J) (num 3)) ≐ scorerCap q J := by
  let F := RetainedPrincipalCircleBudget.circleCap q J
  let M := scorerCap q J
  have e : Γ ⊢[PRAAx] F ≐ M := by unfold F M scorerCap RetainedPrincipalCircleBudget.circleCap; ipra_ring
  have large : Γ ⊢[PRAAx] le (num 3) F := le_congr (.eqRefl _) e.eqSymm (scorer_cap_large q J hq)
  exact (by ipra_ring : Γ ⊢[PRAAx] one+(two+monus F (num 3)) ≐ num 3+monus F (num 3)).eqTrans
    ((eq_add_of_le large).eqSymm.eqTrans e)

theorem nonprincipal_budget_exact (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] one+monus (scorerCap q J) one ≐ scorerCap q J :=
  (eq_add_of_le (le_trans (Common.one_le_succ two) (scorer_cap_large q J hq))).eqSymm

theorem wide_query_unit (J R ξ : PTm n) (top : Bool)
    (h : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one) :
    Γ ⊢[PRAAx] bounded (wideQuery R (radiusMark J R top) ξ) one one :=
  bounded_radius_mono _ _ _ _ _ (Common.one_le_succ (num 44)) (le_refl one)
    (le_of_eq_add (d := one) (by ipra_ring)) (computed_wide_query_bound J R ξ top h)

private theorem subst_reportSplitStage {m : ℕ} (σ : Fin n → PTm m) (q J L : PTm n) :
    Syn.subst σ (reportSplitStage q J L) = reportSplitStage (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ L) := by
  simp only [reportSplitStage, PrincipalTaylorPrescribedBudget.prescribedStage,PTm.subst_pred,
    PrincipalRightGridFormula.samplingPrecisionT,QuarticTaylorBudgets.subst_strictBinaryLength,
    PrincipalTaylorPrescribedAcceptance.subst_resolutionT,PTm.subst_add,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

def principalRoots (q J L : PTm n) : PTm n := PrincipalTaylorSplit.roots q J (reportSplitStage q J L)
ipra_subst principalRoots [PrincipalTaylorSplit.subst_roots,subst_reportSplitStage]

def nonprincipalRoots (q ordinal J k : PTm n) : PTm n :=
  let A := entry (block q) ordinal
  NonprincipalExponentTaylorSplit.roots (sndT A) q (fstT A) J k
ipra_subst nonprincipalRoots [NonprincipalExponentTaylorSplit.subst_roots,subst_block,subst_entry]

private theorem principal_bound_at (q J L ξ : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hξ : Γ ⊢[PRAAx] canonical ξ ⋏ qnormSq ξ ≐ fraction one one) :
    Γ ⊢[PRAAx] bounded (affineProduct J (principalRoots q J L) ξ top) (unit (chargeExponent (scorerCap q J))) one := by
  let k := reportSplitStage q J L
  let S := PrincipalTaylorSplit.source q J (succ k)
  let B := horizon q J (succ k)
  let T := splitStage q J k
  let R := principalRoots q J L
  let w := wideQuery R (radiusMark J R top) ξ
  let M := scorerCap q J
  have hs : Γ ⊢[PRAAx] status S B ≐ one :=
    (returned_status S B T).eqSymm.eqTrans (report_split_success q J L hq hL)
  have hw : Γ ⊢[PRAAx] bounded w one one := wide_query_unit J R ξ top hξ.andE₂
  have proof := RetainedHorizontalPrincipalChart.split_cap_at q J L _ w top hq hL hw
    (RetainedPrincipalCircleCap.scorer_cap_at q J L w top hq hL hw)
  exact affine_bound_at S B T J M ξ top hs (RetainedHorizontalPrincipalChart.center_lower q J L top hq hL)
    hξ (bound_congr (.eqRefl _) (principal_budget_exact q J hq) (.eqRefl _) proof)

private theorem nonprincipal_bound_at (q ordinal J k ξ : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hξ : Γ ⊢[PRAAx] canonical ξ ⋏ qnormSq ξ ≐ fraction one one) :
    Γ ⊢[PRAAx] bounded (affineProduct J (nonprincipalRoots q ordinal J k) ξ top)
      (unit (chargeExponent (scorerCap q J))) one := by
  let A := entry (block q) ordinal
  let S := NonprincipalExponentTaylorSplit.source (sndT A) q (fstT A) J (succ k)
  let B := horizon q J (succ k)
  let T := splitStage q J k
  let R := nonprincipalRoots q ordinal J k
  let w := wideQuery R (radiusMark J R top) ξ
  let M := scorerCap q J
  have hs : Γ ⊢[PRAAx] status S B ≐ one :=
    (returned_status S B T).eqSymm.eqTrans (RetainedHorizontalNonprincipalCenter.split_success q ordinal J k hq ho hk)
  have hw : Γ ⊢[PRAAx] bounded w one one := wide_query_unit J R ξ top hξ.andE₂
  have proof := RetainedHorizontalNonprincipalChart.split_cap_at q ordinal J k _ w top hq ho hk hw
    (RetainedNonprincipalCircleCap.scorer_cap_at q ordinal J k w top hq ho hk hw)
  exact affine_bound_at S B T J M ξ top hs (RetainedHorizontalNonprincipalCenter.center_lower q ordinal J k top hq ho hk)
    hξ (bound_congr (.eqRefl _) (nonprincipal_budget_exact q J hq) (.eqRefl _) proof)

theorem principal_affine_cap (q J L : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    Γ ⊢[PRAAx] affineBoundaryCap J (principalRoots q J L) (chargeExponent (scorerCap q J)) top := by
  refine .allI (.impI ?_)
  let s (x : PTm n) := Syn.shift x
  let ξ : PTm (n+1) := var 0
  let Δ := (canonical ξ ⋏ qnormSq ξ ≐ fraction one one) :: Γ.map Fm.shift
  have qq : Δ ⊢[PRAAx] le one (s q) := by simpa [Δ,s,Fm.shift,Syn.shift] using hq.shift.wk
  have ll : Δ ⊢[PRAAx] le (num 8) (s L) := by simpa [Δ,s,Fm.shift,Syn.shift] using hL.shift.wk
  simpa only [Δ,s,ξ,Syn.shift,subst_principalRoots,subst_scorerCap,subst_chargeExponent] using
    principal_bound_at (s q) (s J) (s L) ξ top qq ll (Prf.hyp0 : Δ ⊢[PRAAx] canonical ξ ⋏ qnormSq ξ ≐ fraction one one)

theorem nonprincipal_affine_cap (q ordinal J k : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q)) (hk : Γ ⊢[PRAAx] le (num 550) k) :
    Γ ⊢[PRAAx] affineBoundaryCap J (nonprincipalRoots q ordinal J k) (chargeExponent (scorerCap q J)) top := by
  refine .allI (.impI ?_)
  let s (x : PTm n) := Syn.shift x
  let ξ : PTm (n+1) := var 0
  let Δ := (canonical ξ ⋏ qnormSq ξ ≐ fraction one one) :: Γ.map Fm.shift
  have qq : Δ ⊢[PRAAx] le one (s q) := by simpa [Δ,s,Fm.shift,Syn.shift] using hq.shift.wk
  have oo : Δ ⊢[PRAAx] lt (s ordinal) (count (s q)) := by simpa [Δ,s,Fm.shift,Syn.shift] using ho.shift.wk
  have kk : Δ ⊢[PRAAx] le (num 550) (s k) := by simpa [Δ,s,Fm.shift,Syn.shift] using hk.shift.wk
  simpa only [Δ,s,ξ,Syn.shift,subst_nonprincipalRoots,subst_scorerCap,subst_chargeExponent] using
    nonprincipal_bound_at (s q) (s ordinal) (s J) (s k) ξ top qq oo kk
      (Prf.hyp0 : Δ ⊢[PRAAx] canonical ξ ⋏ qnormSq ξ ≐ fraction one one)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskScorerCap
