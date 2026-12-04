import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformReportQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightScheduledFold

/-! Retiming the whole scheduled principal fold keeps the original selected vertices and weights. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightUniformReportFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalRiemannRefinement (sum_distance)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSumSegments (segment_lookup subst_segment)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianTaylorSplitLogDerivative (logDerivative)
open PrincipalPoleContourGuards (pole subst_pole)
open PrincipalRightCofinalReport (reportLength)
open PrincipalRightCorrectedFold (principalFoldBody subst_foldWithPoleData)
open PrincipalRightScheduledQuotient (scheduledPrincipalRow)
open PrincipalRightScheduledFold (scheduledFoldData scheduledRightFold scheduled_fold_body_at)
open PrincipalRightUniformReportQuotient (quotientStage subst_quotientStage uniform_quotients_at_report)
open PrincipalTaylorSplit (subst_roots subst_source)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedRegularContourColumns (windowWeights)
open RetainedRightContourPrecision (windowQueries)
open RetainedRightContourRootSum (query_lookup rowWeight subst_queryRows subst_weightRows weight_lookup)
open RetainedRightContourValueTransfer (weightNumerator weightDenominator weight_bound weight_denominator_positive
  subst_weightNumerator subst_weightDenominator window_index)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst reportLength

private theorem subst_report_stage {m : ℕ} (σ : Fin n → PTm m) (q J L : PTm n) :
    Syn.subst σ (reportSplitStage q J L) = reportSplitStage (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ L) := by
  simp only [reportSplitStage,PrincipalTaylorPrescribedBudget.prescribedStage,PTm.subst_pred,
    PrincipalRightGridFormula.samplingPrecisionT,QuarticTaylorBudgets.subst_strictBinaryLength,
    PrincipalTaylorPrescribedAcceptance.subst_resolutionT,PTm.subst_add,PTm.subst_num,
    PTm.subst_succ,PTm.subst_zero]

ipra_subst scheduledFoldData [subst_report_stage,subst_source,subst_roots,subst_pole]

private theorem read_row (q J L V W i : PTm n) {z w : PTm n}
    (hz : Γ ⊢[PRAAx] entry V i ≐ z) (hw : Γ ⊢[PRAAx] entry W i ≐ w) :
    Γ ⊢[PRAAx] inst2 principalFoldBody i (scheduledFoldData q J L V W) ≐ qmul w (scheduledPrincipalRow q J L z) := by
  refine (scheduled_fold_body_at q J L V W i).eqTrans (qmul_congr hw ?_)
  let C := PrincipalTaylorSplit.source q J (succ (reportSplitStage q J L))
  let p := pole J
  change Γ ⊢[PRAAx] qsub (logDerivative C (entry V i)) (reciprocal (qsub (entry V i) p)) ≐
    qsub (logDerivative C z) (reciprocal (qsub z p))
  ipra_congr (qsub (logDerivative (var 0) (var 1)) (reciprocal (qsub (var 1) (var 2))) : PTm 3)
    with [.eqRefl C,hz,.eqRefl p] using [logDerivative]

/-- Both prescribed reports pay the same physical threshold. The mesh factor
cancels against the number of original right-window summands. -/
theorem scheduled_fold_retiming (K y h q J L L' S H U r : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hU : Γ ⊢[PRAAx] le U (S*H))
    (hL : Γ ⊢[PRAAx] le (reportLength (quotientStage q J r H)) L)
    (hL' : Γ ⊢[PRAAx] le (reportLength (quotientStage q J r H)) L') :
    Γ ⊢[PRAAx] distanceBounded (scheduledRightFold K y h q J L S H U)
      (scheduledRightFold K y h q J L' S H U) ((two*H)*weightNumerator y h) ((num 6*h)*unit r) := by
  let M := two*U
  let V := windowQueries J S H U
  let W := windowWeights K y h S H U
  let A := weightNumerator y h
  let D := weightDenominator h S
  let E := unit r
  let G := (num 6*h)*E
  have hD : Γ ⊢[PRAAx] le one D := weight_denominator_positive h S hh hS
  have hE : Γ ⊢[PRAAx] le one E := unit_positive r
  have hDE := positive_product D E hD hE
  have raw : Γ ⊢[PRAAx] distanceBounded (scheduledRightFold K y h q J L S H U)
      (scheduledRightFold K y h q J L' S H U) (M*(A*one)) (D*E) := by
    refine sum_distance principalFoldBody principalFoldBody M (scheduledFoldData q J L V W)
      (scheduledFoldData q J L' V W) (A*one) (D*E) hDE (.allI (.impI ?_))
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let j := monus (s S*s H) (s U)+i
    let Δ := lt i (s M) :: Γ.map Fm.shift
    let V' := windowQueries (s J) (s S) (s H) (s U)
    let W' := windowWeights (s K) (s y) (s h) (s S) (s H) (s U)
    let z := centeredVertex (s J) (s S) (s H) (two*s S) j
    let w := rowWeight (s K) (s y) (s h) (s S) (s H) j
    have hi : Δ ⊢[PRAAx] lt i (two*s U) := by
      have ha : Δ ⊢[PRAAx] lt i (s M) := Prf.hyp0
      simpa only [s,M,Syn.shift,PTm.subst_mul,two,PTm.subst_succ,PTm.subst_zero] using ha
    have hU' : Δ ⊢[PRAAx] le (s U) (s S*s H) := by
      have ha : Δ ⊢[PRAAx] le (s U) (s (S*H)) := (Order.shift_le hU).wk
      simpa only [s,Syn.shift,PTm.subst_mul] using ha
    have hj := window_index (s S) (s H) (s U) i hU' hi
    have ez : Δ ⊢[PRAAx] entry V' i ≐ z := (segment_lookup _ _ _ _ hi).eqTrans (query_lookup _ _ _ _ hj)
    have ew : Δ ⊢[PRAAx] entry W' i ≐ w := (segment_lookup _ _ _ _ hi).eqTrans (weight_lookup _ _ _ _ _ _ hj)
    have hL₀ : Δ ⊢[PRAAx] le (reportLength (quotientStage (s q) (s J) (s r) (s H))) (s L) := by
      have hs : Δ ⊢[PRAAx] le (s (reportLength (quotientStage q J r H))) (s L) := (Order.shift_le hL).wk
      simpa only [s,Syn.shift,subst_reportLength,subst_quotientStage] using hs
    have hL₁ : Δ ⊢[PRAAx] le (reportLength (quotientStage (s q) (s J) (s r) (s H))) (s L') := by
      have hs : Δ ⊢[PRAAx] le (s (reportLength (quotientStage q J r H))) (s L') := (Order.shift_le hL').wk
      simpa only [s,Syn.shift,subst_reportLength,subst_quotientStage] using hs
    have hH' : Δ ⊢[PRAAx] le (s H) (s J+num 8) := by
      have ha : Δ ⊢[PRAAx] le (s H) (s (J+num 8)) := (Order.shift_le hH).wk
      simpa only [s,Syn.shift,PTm.subst_add,PTm.subst_num] using ha
    have hS' : Δ ⊢[PRAAx] le one (s S) := (Order.shift_one_le hS).wk
    have hy' : Δ ⊢[PRAAx] le one (s y) := (Order.shift_one_le hy).wk
    have hh' : Δ ⊢[PRAAx] le one (s h) := (Order.shift_one_le hh).wk
    have rate := uniform_quotients_at_report (s q) (s J) (s r) (s S) (s H) j (s L) (s L')
      (Order.shift_one_le hq).wk hS' (le_of_lt hj) hH' hL₀ hL₁
    have ht := weight_bound (s K) (s y) (s h) (s S) (s H) j hy' hh' hS'
    have hd := weight_denominator_positive (s h) (s S) hh' hS'
    have at₀ := read_row (s q) (s J) (s L) V' W' i ez ew
    have at₁ := read_row (s q) (s J) (s L') V' W' i ez ew
    have rowDistance := distance_congr at₀.eqSymm at₁.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_mul_left hd (unit_positive (s r)) ht rate)
    change Δ ⊢[PRAAx] distanceBounded (inst2 principalFoldBody i (s (scheduledFoldData q J L V W)))
      (inst2 principalFoldBody i (s (scheduledFoldData q J L' V W))) (s (A*one)) (s (D*E))
    simpa only [s,Syn.shift,V,W,V',W',A,D,E,subst_scheduledFoldData,windowQueries,windowWeights,
      subst_segment,subst_queryRows,subst_weightRows,PTm.subst_monus,PTm.subst_mul,PTm.subst_succ,
      PTm.subst_zero,subst_weightNumerator,subst_weightDenominator,subst_unit,two] using rowDistance
  have hG : Γ ⊢[PRAAx] le one G := positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 5)) hh) hE
  have budget : Γ ⊢[PRAAx] le ((M*(A*one))*G) (((two*H)*A)*(D*E)) :=
    le_congr (by dsimp only [M]; ipra_ring) (by dsimp only [D,weightDenominator,G]; ipra_ring)
      (mul_le_mul_left (two*A*G) hU)
  exact distance_radius_mono _ _ _ _ _ _ hDE hG budget raw

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightUniformReportFold
