import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorActiveRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorPrescribedAgreement

/-! An absolute comparison at the original principal scorer's full
acceptance threshold, using the narrower disk at its active vertices. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorActiveAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open CountedGridResolutionTerm (precisionExponentT resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedVertexNormSamples (principalValue subst_principalValue)
open NonprincipalTaylorWideWeight (radiusNumeratorAt)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalRegularizedCofinalTail (subst_rawCorrected)
open PrincipalRightGridFormula (denominatorT denominator_positive firstT denominator_le_of_active samplingPrecisionT)
open PrincipalTaylorActiveRadius (centered_vertex_quarter_gap)
open PrincipalTaylorCommonCutoff (report_integral_radius_at)
open PrincipalTaylorCommonPoleTable (scheduled_retimed_error_paid)
open PrincipalTaylorOuterAgreement (against_active_window comparisonCost)
open PrincipalTaylorOuterRows (samplingClock)
open PrincipalTaylorPrescribedAgreement (cost_bits report_length_paid workingPrecision)
open PrincipalTaylorPrescribedBudget (activeShell active_guards prescribedStage prescribed_stage_eq suffixPrecision)
open PrincipalTaylorSharedObservation (rawCorrected)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterPrunedSampling (inputPrecision shortCutoff)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedTaylorWideCutoffTail (anchor_decomposition reducedAnchor)
open RetainedWideVertexAgreement (query_eq_vertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sample (q J L a b tpos tneg den z : PTm n) : PTm n :=
  let k := prescribedStage q J L
  let s := workingPrecision q J k
  let t := activeShell q J s k
  let N := shortCutoff q t
  let B := binaryLength q+two*t
  let P := inputPrecision s N
  let K := samplingClock q J k B P b
  rawCorrected N q K P a b tpos tneg den (anchor J) z

/-- At the counted report resolution, the literal sampling precision
has dyadic denominator eight times the report resolution. -/
theorem sampling_denominator (q J L : PTm n) :
    Γ ⊢[PRAAx] unit (prescribedStage q J L) ≐ num 8*resolutionT q L (J+num 8) := by
  let E := precisionExponentT q L (J+num 8)
  let D := resolutionT q L (J+num 8)
  have k : Γ ⊢[PRAAx] prescribedStage q J L ≐ succ E+num 3 :=
    (prescribed_stage_eq q J L).eqTrans (by change Γ ⊢[PRAAx] E+num 4 ≐ succ E+num 3; ipra_ring)
  exact (congrAp2 powF k (.eqRefl two)).eqTrans
    ((pw_add two (succ E) (num 3)).eqTrans ((congrMul (.eqRefl D) (pw_numeral 2 3)).eqTrans (mul_comm _ _)))

/-- At the exact original Taylor stage and active radius, the common
prefix and the stored retiming together cost at most `7/(16D)`. -/
theorem against_prescribed (q J L a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b tpos tneg den)
      (radiusNumeratorAt 3 (succ (succ (reducedAnchor J)))) (num 4)) :
    let D := resolutionT q L (J+num 8)
    let z := centeredQuery J a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (sample q J L a b tpos tneg den z)
      (principalValue q J (samplingPrecisionT D) z) (num 7) (num 16*D) := by
  let D := resolutionT q L (J+num 8)
  let k := prescribedStage q J L
  let s := workingPrecision q J k
  let t := activeShell q J s k
  let N := shortCutoff q t
  let B := binaryLength q+two*t
  let C := comparisonCost q (anchor J)
  let z := centeredQuery J a b tpos tneg den
  have hs := add_le_add_left k (cost_bits q J hq)
  have g := active_guards q J L s hq hL hs
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_mul _ _ hq (unit_positive _)
  have wide := against_active_window q J s k N B (suffixPrecision q J s k) a b tpos tneg den
    hq hb hd hz hN g.radiusCap g.shorter g.mesh g.adjacent g.suffix g.sumPaid
  have pay : Γ ⊢[PRAAx] le (C*unit k) (one*unit s) :=
    le_congr (.eqRefl _) (((mul_comm _ _).eqTrans (pw_add two k (binaryLength C)).eqSymm).eqTrans (one_mul _).eqSymm)
      (mul_le_mul_right (unit k) (binary_length_correct C).andE₁)
  have single := distance_radius_mono _ _ _ _ _ _ (unit_positive s) (unit_positive k) pay wide
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have h16 : Γ ⊢[PRAAx] le one (num 16*D) := Common.one_le_mul _ _ (Common.one_le_succ (num 15)) hD
  have scale := sampling_denominator (Γ := Γ) q J L
  have rescale : Γ ⊢[PRAAx] le (one*(num 16*D)) (two*unit k) :=
    le_congr (by ipra_ring) (congrMul (.eqRefl two) scale.eqSymm) (le_refl (two*(num 8*D)))
  have first := distance_radius_mono _ _ _ _ _ _ (unit_positive k) h16 rescale single
  have retimeScale : Γ ⊢[PRAAx] unit (succ k) ≐ num 16*D :=
    (pw_succ two k).eqTrans ((congrMul scale (.eqRefl two)).eqTrans (by ipra_ring))
  have second := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) retimeScale
    (scheduled_retimed_error_paid q J k z hq
      (GaussianCoefficientNameBounds.bounded_radius_mono_one (le_succ_self (anchor J))
        (report_integral_radius_at 3 J z hz)))
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ h16 first second)

theorem quarter_numerator (J : PTm n) :
    Γ ⊢[PRAAx] monus (num 4*anchor J) one ≐ radiusNumeratorAt 3 (succ (succ (reducedAnchor J))) := by
  have hA : Γ ⊢[PRAAx] anchor J ≐ succ (succ (succ (reducedAnchor J))) :=
    (anchor_decomposition J).eqTrans (by ipra_ring)
  exact Common.monus_of_eq ((congrMul (.eqRefl (num 4)) hA).eqTrans
    (by unfold radiusNumeratorAt; ipra_ring))

/-- The acceptance-scale accuracy holds at every active vertex of the
actual principal scorer mesh. -/
theorem scorer_vertex (q J L i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hl : Γ ⊢[PRAAx] le (firstT q L (J+num 8) (resolutionT q L (J+num 8))) i)
    (hr : Γ ⊢[PRAAx] le i (num 4*denominatorT q L (J+num 8) (resolutionT q L (J+num 8))))
    (hj : Γ ⊢[PRAAx] le j (two*(J+num 8)*denominatorT q L (J+num 8) (resolutionT q L (J+num 8)))) :
    let H := J+num 8
    let D := resolutionT q L H
    let S := denominatorT q L H D
    let z := centeredVertex J S H i j
    Γ ⊢[PRAAx] distanceBounded (sample q J L i S j (S*H) S z)
      (principalValue q J (samplingPrecisionT D) z) (num 7) (num 16*D) := by
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  let w := centeredQuery J i S j (S*H) S
  let z := centeredVertex J S H i j
  have hS := denominator_positive q L H D hq (le_trans (Common.one_le_succ (num 7)) hL) (unit_positive _)
  have left := denominator_le_of_active q L H D i hl
  have row : Γ ⊢[PRAAx] two*H*S ≐ two*(H*S) := by ipra_ring
  have top : Γ ⊢[PRAAx] le j (two*(H*S)) := le_congr (.eqRefl j) row hj
  have e := query_eq_vertex J S H i j hS
  have hz : Γ ⊢[PRAAx] bounded w (radiusNumeratorAt 3 (succ (succ (reducedAnchor J)))) (num 4) :=
    bound_congr e.eqSymm (quarter_numerator J) (.eqRefl _)
      (centered_vertex_quarter_gap J S H i j hS left hr top (le_refl H))
  have raw := against_prescribed q J L i S j (S*H) S hq hL hS hS hz
  have read : Γ ⊢[PRAAx] principalValue q J (samplingPrecisionT D) w ≐ principalValue q J (samplingPrecisionT D) z := by
    ipra_congr (principalValue (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl _,.eqRefl _,.eqRefl _,e] using [subst_principalValue]
  have readRaw : Γ ⊢[PRAAx] sample q J L i S j (S*H) S w ≐ sample q J L i S j (S*H) S z := by
    let k := prescribedStage q J L
    let s := workingPrecision q J k
    let t := activeShell q J s k
    let N := shortCutoff q t
    let P := inputPrecision s N
    let K := samplingClock q J k (binaryLength q+two*t) P S
    change Γ ⊢[PRAAx] rawCorrected N q K P i S j (S*H) S (anchor J) w ≐
      rawCorrected N q K P i S j (S*H) S (anchor J) z
    ipra_congr (rawCorrected (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
      (var 8) (var 9) (var 10) : PTm 11) with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,
        .eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,e] using [subst_rawCorrected]
  exact distance_congr readRaw read (.eqRefl _) (.eqRefl _) raw

/-- The literal report's principal value meets the same error budget. -/
theorem report_vertex (q N y i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let J := reportJT q y
    let L := reportLT N
    let H := J+num 8
    let D := resolutionT q L H
    let S := denominatorT q L H D
    (Γ ⊢[PRAAx] le (firstT q L H D) i) →
    (Γ ⊢[PRAAx] le i (num 4*S)) → (Γ ⊢[PRAAx] le j (two*H*S)) →
    let z := centeredVertex J S H i j
    Γ ⊢[PRAAx] distanceBounded (sample q J L i S j (S*H) S z)
      (principalValue q J (samplingPrecisionT D) z) (num 7) (num 16*D) :=
  scorer_vertex q (reportJT q y) (reportLT N) i j hq (report_length_paid N hN)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorActiveAgreement
