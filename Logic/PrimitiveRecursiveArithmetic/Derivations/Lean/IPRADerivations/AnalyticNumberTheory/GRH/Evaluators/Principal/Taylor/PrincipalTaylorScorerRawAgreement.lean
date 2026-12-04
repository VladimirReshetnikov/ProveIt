import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorVertexAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightGridFormula

/-! Compare the original principal scorer with one raw sampling schedule
at every active vertex. The resolution pays the original sampling stage. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorScorerRawAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono distance_radius_mono_den distance_symmetric distance_triangle_same)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedVertexNormSamples (principalValue subst_principalValue vertexValues values_zero)
open PrincipalRightGridFormula (denominatorT denominator_positive firstT denominator_le_of_active samplingPrecisionT)
open PrincipalTaylorOuterAgreement (comparisonCost)
open PrincipalTaylorOuterRows (rawSamplingClock)
open PrincipalTaylorSharedObservation (rawCorrected)
open PrincipalRegularizedCofinalTail (subst_rawCorrected)
open PrincipalTaylorStageAgreement (pairCost)
open PrincipalTaylorVertexAgreement (principal_slot)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (strictBinaryLength)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterPrunedSampling (shortCutoff)
open RetainedLocalComparisonSchedule (degreeStage outerShell outerPrecision scale)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RetainedTaylorDegreeBudget (innerNumerator)
open RetainedWideVertexAgreement (query_eq_vertex)
open RightGridVertexTranslation (centered_vertex_inner_disk)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def ambient (H : PTm n) : PTm n := H+num 10*(num 4+H)
private def budget (q J : PTm n) : PTm n := comparisonCost q (anchor J)+two
private def precision (q J s : PTm n) : PTm n := s+binaryLength (budget q J)
private def outerAccuracy (q J s H : PTm n) : PTm n :=
  succ (precision q J s+binaryLength (pairCost q J H (num 4+H)))

/-- This stage pays both the principal retiming and the single raw
sampling schedule, uniformly in the mesh and vertex indices. -/
def requiredStage (q J s H : PTm n) : PTm n := degreeStage q J (outerAccuracy q J s H) (ambient H)

/-- Keep the literal scorer and choose a resolution that pays its
original sampling clock and any independently prescribed resolution. -/
def paidResolution (q J s H D : PTm n) : PTm n := maximum D (unit (requiredStage q J s H))

def cutoff (q J s H : PTm n) : PTm n := shortCutoff q (outerShell q J (outerAccuracy q J s H) (ambient H))

def phasePrecision (q J s H : PTm n) : PTm n := outerPrecision q J (outerAccuracy q J s H) (ambient H)

def weightPrecision (q J s H S : PTm n) : PTm n := rawSamplingClock q J (outerAccuracy q J s H) (ambient H) S

def rawSample (q J s S H i j : PTm n) : PTm n :=
  rawCorrected (cutoff q J s H) q (weightPrecision q J s H S) (phasePrecision q J s H)
    i S j (S*H) S (anchor J) (centeredVertex J S H i j)

private theorem retiming_stage_paid (q J s H : PTm n) :
    Γ ⊢[PRAAx] le (PrincipalTaylorVertexAgreement.stage q J (precision q J s) H) (requiredStage q J s H) := by
  let t := precision q J s+binaryLength (pairCost q J H (num 4+H))
  let R := ambient H
  let v := scale q J t R
  have advance : Γ ⊢[PRAAx] scale q J (succ t) R ≐ succ v := by unfold v scale; ipra_ring
  have step : Γ ⊢[PRAAx] le (succ (unit v)) (unit (succ v)) :=
    le_congr (by ipra_ring) ((pw_succ two v).eqTrans (by unfold unit; ipra_ring)).eqSymm
      (add_le_add_left (unit v) (unit_positive v))
  exact le_congr (.eqRefl _) (congrAp2 powF advance (.eqRefl two)).eqSymm step

/-- At a fixed mesh denominator the same cutoff and clocks work for
all original vertices, and the raw reference remains the same for
every later literal scorer stage. -/
theorem against_stage (q J s S H i j k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hl : Γ ⊢[PRAAx] le S (num 32*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (requiredStage q J s H) k) :
    Γ ⊢[PRAAx] distanceBounded (rawSample q J s S H i j) (entry (vertexValues q J k S H i j) zero)
      one (unit s) := by
  let t := precision q J s
  let u := outerAccuracy q J s H
  let r := requiredStage q J s H
  let C := budget q J
  let z := centeredQuery J i S j (S*H) S
  let w := centeredVertex J S H i j
  let N := cutoff q J s H
  let K := weightPrecision q J s H S
  let P := phasePrecision q J s H
  have e := query_eq_vertex J S H i j hS
  have hj' : Γ ⊢[PRAAx] le j (two*(H*S)) := le_congr (.eqRefl _) (congrMul (.eqRefl two) (mul_comm _ _)) hj
  have hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128) :=
    GaussianRationalReciprocal.bound_congr e.eqSymm (.eqRefl _) (.eqRefl _)
      (equivalent_inner_radius J w (centered_vertex_inner_disk J S H i j hS hl hr hj' hH))
  have start := PrincipalTaylorOuterAgreement.against_later_original q J u (ambient H) i S j (S*H) S hq hS hS hz
  have read : Γ ⊢[PRAAx] principalValue q J r z ≐ entry (vertexValues q J r S H i j) zero := by
    have eq : Γ ⊢[PRAAx] principalValue q J r z ≐ principalValue q J r w := by
      ipra_congr (principalValue (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl _,.eqRefl _,.eqRefl _,e] using [subst_principalValue]
    exact eq.eqTrans (values_zero q J r w).eqSymm
  have raw_eq : Γ ⊢[PRAAx] rawCorrected N q K P i S j (S*H) S (anchor J) z ≐ rawSample q J s S H i j := by
    change Γ ⊢[PRAAx] rawCorrected N q K P i S j (S*H) S (anchor J) z ≐
      rawCorrected N q K P i S j (S*H) S (anchor J) w
    ipra_congr (rawCorrected (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
      (var 8) (var 9) (var 10) : PTm 11) with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,
        .eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,e] using [subst_rawCorrected]
  have ht : Γ ⊢[PRAAx] le t u := le_trans (le_add_right _ _) (le_succ_self _)
  have hU := unit_positive (Γ := Γ) t
  have raw := distance_radius_mono_den hU (unit_monotone ht)
    (distance_congr raw_eq read (.eqRefl _) (.eqRefl _) start)
  have floor := retiming_stage_paid (Γ := Γ) q J s H
  have reference := principal_slot q J t S H i j r hq hS hl hr hj hH floor
  have stored := principal_slot q J t S H i j k hq hS hl hr hj hH (le_trans floor hk)
  have cross := distance_triangle_same _ _ _ _ _ _ hU raw
    (distance_triangle_same _ _ _ _ _ _ hU reference (distance_symmetric _ _ _ _ hU stored))
  have paid : Γ ⊢[PRAAx] le (C*unit s) (one*unit t) :=
    le_congr (.eqRefl _) (((mul_comm _ _).eqTrans (pw_add two s (binaryLength C)).eqSymm).eqTrans (one_mul _).eqSymm)
      (mul_le_mul_right (unit s) (binary_length_correct C).andE₁)
  exact distance_radius_mono _ _ _ _ _ _ hU (unit_positive s) paid
    (distance_congr (.eqRefl _) (.eqRefl _) (by unfold C budget; ipra_ring) (.eqRefl _) cross)

/-- The original prescribed resolution can be used whenever its
unchanged stage already reaches the required raw comparison floor. -/
theorem against_scorer (q J s L H D i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L) (hD : Γ ⊢[PRAAx] le one D)
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le (firstT q L H D) i)
    (hr : Γ ⊢[PRAAx] le i (num 4*denominatorT q L H D))
    (hj : Γ ⊢[PRAAx] le j (two*H*denominatorT q L H D))
    (hstage : Γ ⊢[PRAAx] le (requiredStage q J s H) (samplingPrecisionT D)) :
    let S := denominatorT q L H D
    let k := samplingPrecisionT D
    Γ ⊢[PRAAx] distanceBounded (rawSample q J s S H i j)
      (principalValue q J k (centeredVertex J S H i j)) one (unit s) := by
  let S := denominatorT q L H D
  let k := samplingPrecisionT D
  have hS := denominator_positive q L H D hq hL hD
  have left : Γ ⊢[PRAAx] le S (num 32*i) :=
    le_trans (denominator_le_of_active q L H D i hl)
      (mul_le_mul_right i (le_of_eq_add (d := num 30) (by ipra_ring)))
  have top : Γ ⊢[PRAAx] le j (two*(S*H)) := le_congr (.eqRefl _) (by ipra_ring) hj
  exact distance_congr (.eqRefl _) (values_zero q J k (centeredVertex J S H i j)) (.eqRefl _) (.eqRefl _)
    (against_stage q J s S H i j k hq hS left hr top hH hstage)

/-- Any resolution meeting the explicit dyadic floor pays the exact
sampling stage used by the original scorer. -/
theorem stage_paid (q J s H D : PTm n) (hD : Γ ⊢[PRAAx] le (unit (requiredStage q J s H)) D) :
    Γ ⊢[PRAAx] le (requiredStage q J s H) (samplingPrecisionT D) := by
  have paid : Γ ⊢[PRAAx] le D (unit (strictBinaryLength D)) :=
    le_trans (le_trans (Common.le_add_monus D one) (add_le_add_right _ Common.one_le_two))
      (binary_length_correct _).andE₁
  exact le_trans (LeanProofs.IPRA.Geometry.HypercubeSplit.exp_le_of_pw_le (le_trans hD paid))
    (le_add_left (strictBinaryLength D) two)

theorem paid_resolution (q J s H D : PTm n) :
    Γ ⊢[PRAAx] le D (paidResolution q J s H D) ⋏ le one (paidResolution q J s H D) ⋏
      le (requiredStage q J s H) (samplingPrecisionT (paidResolution q J s H D)) := by
  have floor := maximum_right (Γ := Γ) D (unit (requiredStage q J s H))
  exact .andI (maximum_left _ _) (.andI (le_trans (unit_positive _) floor) (stage_paid q J s H _ floor))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorScorerRawAgreement
