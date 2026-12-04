import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalBoundaryCap
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorPrescribedAgreement

/-! The unchanged principal scorer is within one unit of the paid raw
prefix at a query on the original counted circle. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalBoundaryObservation

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalBoundaryCap (reference_cap)
open CountedDiskPrincipalBoundaryGeometry (chart_query_radius)
open CountedDiskPrincipalSplitChart (reference reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (bounded_radius_mono unit)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric norm_from_distance_same)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GeneratedVertexNormSamples (principalValue subst_principalValue)
open PrincipalTaylorPrescribedAgreement (against_prescribed sample)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSplit (status)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedTaylorDegreeBudget (blockSize innerNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem inner_radius (J S H j w : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] bounded (chartPoint (vertexCenter J S H j) w) (innerNumerator J) (num 128) := by
  let A := anchor J
  have hA := QuarticTaylorBudgets.anchor_positive (Γ := Γ) J
  have h16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
  have h128 : Γ ⊢[PRAAx] le one (num 128) := Common.one_le_succ (num 127)
  have x : Γ ⊢[PRAAx] le one (num 16*A) := Common.one_le_mul _ _ h16 hA
  have y : Γ ⊢[PRAAx] le two (num 128*A) :=
    le_trans (le_of_eq_add (d := num 126) (by ipra_ring))
      (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 128) hA))
  have ex := natEq (eq_add_of_le x)
  have ey := natEq (eq_add_of_le y)
  have read : Γ ⊢[PRAAx] innerNumerator J ≐ monus (num 128*A) two :=
    congrMonus (congrMul (pw_numeral 2 7) (.eqRefl _)) (.eqRefl _)
  have fit : Γ ⊢[PRAAx] le (monus (num 16*A) one*num 128) (monus (num 128*A) two*num 16) := by
    ipra_le sl (zero_le (num 96)) using
      linear_combination 128*ex - 16*ey
  exact bounded_radius_mono _ _ _ _ _ h16 h128 (le_congr (.eqRefl _) (congrMul read.eqSymm (.eqRefl _)) fit)
    (chart_query_radius J S H j w hS hH hj hw)

/-- The finite comparison is at the original prescribed stage, with
the raw principal observation evaluated at the same literal query. -/
theorem from_paid_raw (q J L S H j w a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hquery : Γ ⊢[PRAAx] centeredQuery J a b tpos tneg den ≐ chartPoint (vertexCenter J S H j) w) :
    let z := centeredQuery J a b tpos tneg den
    let c := vertexCenter J S H j
    Γ ⊢[PRAAx] distanceBounded (sample q J L zero a b tpos tneg den z)
      (principalValue q J (prescribedStage q J L) (chartPoint c w)) one one := by
  let z := centeredQuery J a b tpos tneg den
  let c := vertexCenter J S H j
  have hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128) :=
    bound_congr hquery.eqSymm (.eqRefl _) (.eqRefl _) (inner_radius J S H j w hS hH hj hw)
  have eq : Γ ⊢[PRAAx] principalValue q J (prescribedStage q J L) z ≐
      principalValue q J (prescribedStage q J L) (chartPoint c w) := by
    ipra_congr (principalValue (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl q, .eqRefl J, .eqRefl (prescribedStage q J L), hquery] using [subst_principalValue]
  exact distance_congr (.eqRefl _) eq (.eqRefl _) (pw_zero two)
    (against_prescribed q J L zero a b tpos tneg den hq hL hb hd (zero_le _) hz)

/-- A bound on the exact finite raw observation pays the prescribed
reference boundary with two units for the two existing comparisons. -/
theorem reference_cap_from_raw (q J L S H j w a b tpos tneg den M : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hs : Γ ⊢[PRAAx] status q J (reportSplitStage q J L) ≐ one)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hquery : Γ ⊢[PRAAx] centeredQuery J a b tpos tneg den ≐ chartPoint (vertexCenter J S H j) w)
    (hM : Γ ⊢[PRAAx] bounded
      (sample q J L zero a b tpos tneg den (centeredQuery J a b tpos tneg den)) M one) :
    let c := vertexCenter J S H j
    Γ ⊢[PRAAx] bounded (evaluate (reference q J (reportSplitStage q J L) c) w) (two+M) one := by
  have dist := from_paid_raw q J L S H j w a b tpos tneg den hq hL hS hH hj hw hb hd hquery
  have source := norm_from_distance_same (le_refl one)
    (distance_symmetric _ _ _ _ (le_refl one) dist) hM
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (reference_cap q J L S H j w (one+M) hs hS hH hj hw source)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalBoundaryObservation
