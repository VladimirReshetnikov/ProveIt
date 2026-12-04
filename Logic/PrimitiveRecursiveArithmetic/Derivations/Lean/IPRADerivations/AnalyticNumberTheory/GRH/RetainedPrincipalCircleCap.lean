import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHorizontalPrincipalChart
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHorizontalRawChart
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedPrincipalCircleBudget
import IPRADerivations.AnalyticNumberTheory.GRH.PrincipalBoundaryLaterSample
import IPRADerivations.AnalyticNumberTheory.GRH.CountedDiskPrincipalBoundaryPhase

/-! The original principal chart has its exact 200 q (J+8)^2 cap
and computes the report mark at the prescribed stage. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalCircleCap

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskCauchyUnitCircle (unitCircleCap subst_unitCircleCap)
open CountedDiskPrincipalBoundaryPhase (phase_bound_from_coordinate)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric norm_from_distance_same)
open GaussianRationalHorner (canonical)
open GaussianRationalMetric (bounded qnormSq)
open GaussianRationalPowerAlgebra (unit_bounded)
open GaussianRationalReciprocal (bound_congr)
open GeneratedVertexNormSamples (principalValue subst_principalValue)
open PrincipalBoundaryLaterSample
  (alignedBlocks laterPhase laterWeight initial_block_fits later_phase_guards later_base_tail against_original)
open PrincipalRawBoundaryReportArithmetic (initial_alignment initial_blocks_le)
open PrincipalRawWeightDefect (chart_coordinate)
open RawCharacterWeightedPhaseAgreement (coordinate)
open PrincipalTaylorPrescribedAgreement (sample against_prescribed)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open QuarticTaylorBudgets (anchor_positive)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedHorizontalChartProduct (subst_atPoint)
open RetainedHorizontalMarkOfSplit (principalChart)
open RetainedHorizontalMarkSearch (eligible findMark)
open RetainedHorizontalPrincipalChart (scorerCircleCap split_circle_cap prescribed_principal_mark)
open RetainedHorizontalRawChart (queryRe queryDen queryPos queryNeg query_guards)
open RetainedHorizontalWideChart (atPoint query_inside)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedPrincipalCircleBudget (circleCap initial raw_circle_cap)
open RetainedRadiusMark (radiusMark)
open RetainedSelectedMeshSchedule (reportHeightDivisions)
open RetainedTaylorSplitQuotientError (report_anchor_disk)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def scorerBudget (q J : PTm n) : PTm n := two+monus (circleCap q J) (num 3)

ipra_subst circleCap [PTm.subst_num]
ipra_subst scorerBudget [subst_circleCap, PTm.subst_num]

/-- Both raw transfers fit the literal integer circle budget, with one
unit left for replacing the scheduled scorer by the actual split. -/
theorem scorer_cap_at (q J L w : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] bounded (principalValue q J (prescribedStage q J L) (atPoint J w top)) (scorerBudget q J) one := by
  let B := J+num 8
  let V := initial q J
  let M := alignedBlocks q J L
  let a := queryRe w
  let D := queryDen w
  let p := queryPos J w top
  let r := queryNeg J w top
  let z := centeredQuery J a D p r D
  have hB : Γ ⊢[PRAAx] le (num 8) B := le_add_left (num 8) J
  have h32 : Γ ⊢[PRAAx] le one (num 32 : PTm n) := Common.one_le_succ (num 31)
  have guards := query_guards J w top hw
  have hD := guards.andE₁
  have hd := guards.andE₂.andE₁
  have eq := guards.andE₂.andE₂.andE₁
  have co := guards.andE₂.andE₂.andE₂.andE₁
  have mult := guards.andE₂.andE₂.andE₂.andE₂
  have phase := phase_bound_from_coordinate a D p r (J+num 5) hD co
  have inner := bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) (query_inside J w top hw)
  have disk := report_anchor_disk J z inner
  have step := later_phase_guards (Γ := Γ) q J L a D p r D B
  have positive := le_trans (Common.one_le_succ two) step.andE₂.andE₁
  have hV0 : Γ ⊢[PRAAx] le V (succ (num 10*(J+num 11))) :=
    le_trans (initial_blocks_le q (J+num 5) hq)
      (le_of_eq_add (d := num 30) (by ipra_ring))
  have hV : Γ ⊢[PRAAx] le V M := initial_block_fits q J L V hV0
  have align := initial_alignment q (J+num 5) hq
  have start : Γ ⊢[PRAAx] le (num 10*B) (q*V) :=
    le_congr (by dsimp only [B]; ipra_ring) (.eqRefl _) align.andE₂.andE₁
  have capB : Γ ⊢[PRAAx] bounded (coordinate a D p r D) B one :=
    GaussianCoefficientNameBounds.bounded_radius_mono_one
      (le_of_eq_add (d := num 3) (by dsimp only [B]; ipra_ring)) co
  have coord := chart_coordinate (Γ := Γ) (anchor J) a D p r D z (anchor_positive J) (.eqRefl _)
  have pole := later_base_tail q J L V a D p r D z B (num 32)
    hq align.andE₁ hV start hB h32 capB coord hD hD hd
  have raw := raw_circle_cap q J M (laterWeight q J L a D p r D B) (laterPhase q J L a D p r D B)
    a D p r D (anchor J) z hq hD hd hD positive step.andE₂.andE₂.andE₂ hV phase mult pole
  have retime := against_original q J L a D p r D z B hq hD hD disk
  have original := norm_from_distance_same (le_refl one)
    (distance_symmetric _ _ _ _ (le_refl one) retime) raw
  have against := against_prescribed q J L zero a D p r D hq hL hD hD (zero_le _) inner
  have scorer := norm_from_distance_same (le_refl one)
    (distance_symmetric _ _ _ _ (le_refl one) (distance_congr
      (.eqRefl _) (.eqRefl _) (.eqRefl _) (pw_zero two) against)) original
  have e : Γ ⊢[PRAAx] principalValue q J (prescribedStage q J L) z ≐
      principalValue q J (prescribedStage q J L) (atPoint J w top) := by
    ipra_congr (principalValue (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl _,.eqRefl _,.eqRefl _,eq] using [subst_principalValue]
  exact bound_congr e (by unfold scorerBudget; ipra_ring) (.eqRefl _) scorer

private theorem subst_stage {m : ℕ} (σ : Fin n → PTm m) (q J L : PTm n) :
    Syn.subst σ (prescribedStage q J L) = prescribedStage (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ L) := by
  simp only [prescribedStage,PrincipalRightGridFormula.samplingPrecisionT,QuarticTaylorBudgets.subst_strictBinaryLength,
    PrincipalTaylorPrescribedAcceptance.subst_resolutionT,PTm.subst_add,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

theorem scorer_circle_cap (q J L : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    Γ ⊢[PRAAx] scorerCircleCap q J L (scorerBudget q J) top := by
  refine .allI (.impI ?_)
  let s (x : PTm n) := Syn.shift x
  let w : PTm (n+1) := var 0
  let Δ := (canonical w ⋏ qnormSq w ≐ fraction one one) :: Γ.map Fm.shift
  have l : Δ ⊢[PRAAx] le (num 8) (s L) := by
    simpa only [Δ,Fm.shift,s,Syn.shift,subst_le,PTm.subst_num] using hL.shift.wk
  have unit := unit_bounded w (Prf.hyp0 : Δ ⊢[PRAAx] canonical w ⋏ qnormSq w ≐ fraction one one).andE₂
  simpa only [Δ,w,s,Syn.shift,subst_scorerBudget] using
    scorer_cap_at (s q) (s J) (s L) w top (Order.shift_one_le hq).wk l unit

/-- The actual principal split on either original horizontal disk
has the exact analytic cap used in the report. -/
theorem actual_circle_cap (q J L : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    Γ ⊢[PRAAx] unitCircleCap (principalChart q J (reportSplitStage q J L) top)
      (num 200*q*(J+num 8)*(J+num 8)) := by
  let P := principalChart q J (reportSplitStage q J L) top
  let B := J+num 8
  let R := num 200*q*B*B
  let T := one+scorerBudget q J
  have b : Γ ⊢[PRAAx] le one B := le_trans (Common.one_le_succ (num 7)) (le_add_left _ _)
  have rt : Γ ⊢[PRAAx] le (num 3) (circleCap q J) := by
    have q1 := Common.one_le_mul q (B*B) hq (Common.one_le_mul B B b b)
    exact le_trans (le_of_eq_add (d := num 197) (by ipra_ring))
      (le_congr (Common.mul_one_right _) (by unfold circleCap B; ipra_ring) (mul_le_mul_left (num 200) q1))
  have exactCap : Γ ⊢[PRAAx] T ≐ R :=
    (by unfold T scorerBudget; ipra_ring : Γ ⊢[PRAAx] T ≐ num 3+monus (circleCap q J) (num 3)).eqTrans
      ((eq_add_of_le rt).eqSymm.eqTrans (by unfold R B circleCap; ipra_ring))
  let target : Fm PTm 2 := unitCircleCap (var 0) (var 1)
  have cap : Γ ⊢[PRAAx] unitCircleCap P T :=
    split_circle_cap q J L (scorerBudget q J) top hq hL (scorer_circle_cap q J L top hq hL)
  have trans : Γ ⊢[PRAAx] target.subst ![P,R] := by
    refine Prf.eqSubst target ![P,T] ![P,R] ?_ ?_
    · intro i
      fin_cases i
      · exact .eqRefl P
      · exact exactCap
    · simpa only [target,subst_unitCircleCap,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using cap
  simpa only [target,subst_unitCircleCap,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using trans

/-- Both norm conditions and split success are now internal at the
original prescribed principal stage. -/
theorem actual_principal_mark (q J L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    let R := PrincipalTaylorSplit.roots q J (reportSplitStage q J L)
    let a := radiusMark J R true
    let c := radiusMark J R false
    let b := findMark q J R a c
    Γ ⊢[PRAAx] le b (reportHeightDivisions R) ⋏ eligible q J R a c b :=
  prescribed_principal_mark q J L hq hL
    (actual_circle_cap q J L true hq hL) (actual_circle_cap q J L false hq hL)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalCircleCap
