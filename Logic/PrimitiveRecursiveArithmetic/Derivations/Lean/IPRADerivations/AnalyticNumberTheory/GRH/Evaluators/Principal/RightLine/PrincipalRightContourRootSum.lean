import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightStripSplitMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.PrincipalPoleContourGuards
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourRootSum

/-! # The prescribed principal split on the literal right rows -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightContourRootSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open CountedDiskPrincipalSplitChart (reportSplitStage splitBuffer)
open CountedDiskPrincipalSplitCenter (report_split_success)
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (norm_positive)
open GaussianRationalMetric (qsub)
open GaussianRationalReciprocal (reciprocal normNumerator)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianTaylorSplitCore (returned_status subst_returnedPolynomial)
open GaussianTaylorSplitLogDerivative (logDerivative returned_log_derivative)
open PrincipalPoleContourGuards (pole)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSplit (source roots subst_source subst_roots)
open QuadraticRightBoxGrid (centeredVertex)
open QuadraticTaylorSplit (horizon splitStage subst_horizon subst_splitStage)
open RetainedRightContourRootSum (queryRows query_lookup rowCount rowsAgree subst_queryRows subst_rowCount)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst splitBuffer [subst_returnedPolynomial,subst_source,subst_horizon,subst_splitStage]

private theorem subst_report_stage {m : ℕ} (σ : Fin n → PTm m) (q J L : PTm n) :
    Syn.subst σ (reportSplitStage q J L) = reportSplitStage (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ L) := by
  simp only [reportSplitStage,prescribedStage,PTm.subst_pred,
    PrincipalRightGridFormula.samplingPrecisionT,QuarticTaylorBudgets.subst_strictBinaryLength,
    PrincipalTaylorPrescribedAcceptance.subst_resolutionT,PTm.subst_add,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

/-- At a nonvanishing query, the literal prescribed quotient is the
reciprocal sum over its returned occurrences, with their multiplicities. -/
theorem prescribed_log_derivative (q J L z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hz : Γ ⊢[PRAAx] le one (normNumerator (evaluate (splitBuffer q J (reportSplitStage q J L)) z))) :
    let t := reportSplitStage q J L
    let R := roots q J t
    Γ ⊢[PRAAx] logDerivative (splitBuffer q J t) z ≐ rootSum R (length R) z := by
  intro t R
  let P := source q J (succ t)
  let B := horizon q J (succ t)
  let k := splitStage q J t
  have ok := (returned_status (Γ := Γ) P B k).eqSymm.eqTrans (report_split_success q J L hq hL)
  exact returned_log_derivative P B k z ok hz

/-- The checked original right-strip margin supplies the denominator
condition for the prescribed principal quotient. -/
theorem right_strip_log_derivative (q J L S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (two*S) i)
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let t := reportSplitStage q J L
    let R := roots q J t
    let z := centeredVertex J S H i j
    Γ ⊢[PRAAx] logDerivative (splitBuffer q J t) z ≐ rootSum R (length R) z :=
  prescribed_log_derivative q J L _ hq hL
    (norm_positive _ one (num 8) (le_refl one) (Common.one_le_succ (num 7))
      (PrincipalRightStripSplitMargin.split_lower q J L S H i j hq hL hS hleft hright hj hH))

/-- The prescribed principal split supplies the row inputs of the
existing finite Fubini receiver on the original `Re = 2` mesh. -/
theorem principal_right_rows (q J L S H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let t := reportSplitStage q J L
    Γ ⊢[PRAAx] rowsAgree (splitBuffer q J t) (roots q J t) (queryRows J S H) (rowCount S H) := by
  intro t
  refine .allI (.impI ?_)
  let s (x : PTm n) := Syn.shift x
  let j : PTm (n+1) := var 0
  let Δ := lt j (rowCount (s S) (s H)) :: Γ.map Fm.shift
  let t' := reportSplitStage (s q) (s J) (s L)
  let P := splitBuffer (s q) (s J) t'
  let R := roots (s q) (s J) t'
  let z := centeredVertex (s J) (s S) (s H) (two*s S) j
  let v := entry (queryRows (s J) (s S) (s H)) j
  have live : Δ ⊢[PRAAx] lt j (rowCount (s S) (s H)) := Prf.hyp0
  have hL' : Δ ⊢[PRAAx] le (num 8) (s L) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hL.shift.wk
  have hH' : Δ ⊢[PRAAx] le (s H) (s J+num 8) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_add,PTm.subst_num] using hH.shift.wk
  have right : Δ ⊢[PRAAx] le (two*s S) (num 4*s S) :=
    le_of_eq_add (d := two*s S) (by ipra_ring)
  have h := right_strip_log_derivative (s q) (s J) (s L) (s S) (s H) (two*s S) j
    (Order.shift_one_le hq).wk hL' (Order.shift_one_le hS).wk (le_refl _) right (le_of_lt live) hH'
  have he : Δ ⊢[PRAAx] v ≐ z := query_lookup (s J) (s S) (s H) j live
  have el : Δ ⊢[PRAAx] logDerivative P v ≐ logDerivative P z := by
    ipra_congr (logDerivative (var 0) (var 1) : PTm 2) with [.eqRefl P,he] using [logDerivative]
  have er : Δ ⊢[PRAAx] rootSum R (length R) z ≐ rootSum R (length R) v := by
    ipra_congr (rootSum (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl R,.eqRefl _,he.eqSymm]
  simpa only [Δ,s,j,t',t,P,R,v,Syn.shift,subst_rowCount,subst_queryRows,subst_splitBuffer,subst_roots,
    subst_report_stage] using el.eqTrans (h.eqTrans er)

/-- Principal logarithmic derivative with the distinguished simple pole
subtracted. Both inputs are evaluated at the same centered query. -/
def principalRow (q J L z : PTm n) : PTm n :=
  qsub (logDerivative (splitBuffer q J (reportSplitStage q J L)) z) (reciprocal (qsub z (pole J)))

ipra_subst principalRow [logDerivative,subst_report_stage,PrincipalPoleContourGuards.subst_pole]

/-- On the prescribed right strip the corrected row is the same root sum
with one negative occurrence of the fixed pole. -/
theorem principal_row_at_right (q J L S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (two*S) i)
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let z := centeredVertex J S H i j
    let R := roots q J (reportSplitStage q J L)
    Γ ⊢[PRAAx] principalRow q J L z ≐ qsub (rootSum R (length R) z) (reciprocal (qsub z (pole J))) :=
  qsub_congr (right_strip_log_derivative q J L S H i j hq hL hS hleft hright hj hH) (.eqRefl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightContourRootSum
