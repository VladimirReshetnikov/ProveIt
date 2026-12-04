import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalPrincipalCenter

/-! The prescribed principal split at any rational vertex of the right strip. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightStripSplitMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage splitBuffer source_value)
open CountedDiskPrincipalSplitCenter (report_split_success)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same distance_triangle_same)
open GaussianRationalHorner (evaluate positive_product qadd qmul)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalTranslation (evaluate_congr)
open GaussianTaylorSplitCore (returned_status returned_product_evaluation root_count)
open PrincipalRawRightStripReport (active_sample_lower original_precision pole_multiplier_lower)
open PrincipalTaylorActiveAgreement (sample quarter_numerator sampling_denominator)
open PrincipalTaylorActiveRadius (centered_vertex_quarter_gap)
open PrincipalTaylorCommonCutoff (report_integral_radius_at)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSplit (roots leading source)
open QuadraticRightBoxGrid (centeredVertex)
open QuadraticTaylorSplit (horizon splitStage)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedHorizontalPrincipalCenter (transfer_margin)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedWideVertexAgreement (query_eq_vertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original active raw sample at an arbitrary rational right-strip vertex. -/
def activeRightSample (q J L S H i j : PTm n) : PTm n :=
  sample q J L i S j (S*H) S (centeredQuery J i S j (S*H) S)

/-- The raw sample controls the actual scheduled source at the prescribed
clock, and both polynomial quotients have the same positive margin. -/
theorem strip_evaluator_data (q J L S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (two*S) i)
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let D := resolutionT q L (J+num 8)
    let t := reportSplitStage q J L
    let z := centeredVertex J S H i j
    let r := activeRightSample q J L S H i j
    let a := evaluate (source q J (succ t)) z
    let b := evaluate (splitBuffer q J t) z
    Γ ⊢[PRAAx] distanceBounded r a (num 7) (num 16*D) ⋏ bounded z (anchor J) one ⋏
      lower a one (num 8) ⋏ lower b one (num 8) := by
  let D := resolutionT q L (J+num 8)
  let t := reportSplitStage q J L
  let z := centeredQuery J i S j (S*H) S
  let w := centeredVertex J S H i j
  let u := radiusPoint (monus (anchor J) one) one
  have hleft' : Γ ⊢[PRAAx] le S (two*i) :=
    le_trans (le_add_right S S) (le_trans (le_congr (by ipra_ring) (.eqRefl _) hleft)
      (le_of_eq_add (d := i) (by ipra_ring)))
  have hw := centered_vertex_quarter_gap J S H i j hS hleft' hright
    (le_congr (.eqRefl _) (congrMul (.eqRefl two) (mul_comm S H)) hj) hH
  have zw : Γ ⊢[PRAAx] z ≐ w := query_eq_vertex J S H i j hS
  have hz := bound_congr zw.eqSymm (quarter_numerator J) (.eqRefl _) hw
  have hshift := lower_congr (qadd_congr (.eqRefl u) zw.eqSymm) (.eqRefl _) (.eqRefl _)
    (pole_multiplier_lower J S H i j hS hleft)
  have raw := active_sample_lower q J L i S j (S*H) S z hq hS hleft hS hshift
  have sourceClose := PrincipalTaylorActiveAgreement.against_prescribed q J L i S j (S*H) S hq hL hS hS hz
  have disk := report_integral_radius_at 3 J z hz
  have room := bounded_radius_mono_one (le_succ_self (anchor J)) disk
  have native := PrincipalTaylorSplitValueError.scheduled_error q J t z (report_split_success q J L hq hL) room
  have native' := distance_congr (source_value q J L z) (.eqRefl _) (.eqRefl _) (.eqRefl _) native
  have prec := original_precision q J L hq
  have stage : Γ ⊢[PRAAx] succ t ≐ prescribedStage q J L :=
    (Common.pos_of_one_le (le_trans (Common.one_le_succ (num 6)) prec.andE₁)).eqSymm
  have unitEq : Γ ⊢[PRAAx] unit (succ t) ≐ num 8*D :=
    (congrAp2 powF stage (.eqRefl two)).eqTrans (sampling_denominator q J L)
  have hT : Γ ⊢[PRAAx] le one (num 16*D) := positive_product (num 16) D (Common.one_le_succ (num 15)) (unit_positive _)
  have split : Γ ⊢[PRAAx] distanceBounded
      (GeneratedVertexNormSamples.principalValue q J (prescribedStage q J L) z)
      (evaluate (splitBuffer q J t) z) two (num 16*D) :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive _) hT
      (le_congr (by ipra_ring) (congrMul (.eqRefl two) unitEq.eqSymm) (le_refl (two*(num 8*D)))) native'
  have combined := distance_triangle_same _ _ _ (num 7) two (num 16*D) hT sourceClose split
  have close := distance_congr (.eqRefl _) (source_value q J L z).eqSymm (.eqRefl _) (.eqRefl _) sourceClose
  have sourceLow := transfer_margin _ _ D prec.andE₂ raw
    (distance_radius_mono_same hT (le_add_right (num 7) two) close)
  have splitLow := transfer_margin _ _ D prec.andE₂ raw combined
  have sourceAt := evaluate_congr (.eqRefl (source q J (succ t))) zw
  have splitAt := evaluate_congr (.eqRefl (splitBuffer q J t)) zw
  exact .andI (distance_congr (.eqRefl _) sourceAt (.eqRefl _) (.eqRefl _) close)
    (.andI (bound_congr zw (.eqRefl _) (.eqRefl _) disk)
      (.andI (lower_congr sourceAt (.eqRefl _) (.eqRefl _) sourceLow)
        (lower_congr splitAt (.eqRefl _) (.eqRefl _) splitLow)))

/-- The one-eighth lower bound on the actual returned principal buffer
uses the same full report precision at every allowed rational vertex. -/
theorem split_lower (q J L S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (two*S) i)
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] lower (evaluate (splitBuffer q J (reportSplitStage q J L)) (centeredVertex J S H i j)) one (num 8) :=
  (strip_evaluator_data q J L S H i j hq hL hS hleft hright hj hH).andE₂.andE₂.andE₂

/-- The bound reads as the original leading coefficient times the full
ordered root product of the same returned split. -/
theorem root_product_lower (q J L S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (two*S) i)
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let t := reportSplitStage q J L
    let R := roots q J t
    Γ ⊢[PRAAx] lower (qmul (leading q J t)
      (GaussianRationalReconstruction.product R (length R) (centeredVertex J S H i j))) one (num 8) := by
  intro t R
  let P := source q J (succ t)
  let B := horizon q J (succ t)
  let k := splitStage q J t
  let w := centeredVertex J S H i j
  have ok := (returned_status (Γ := Γ) P B k).eqSymm.eqTrans (report_split_success q J L hq hL)
  have count : Γ ⊢[PRAAx] length R ≐ GaussianTaylorSplitCore.degree P B := root_count P B k ok
  have e : Γ ⊢[PRAAx] GaussianRationalReconstruction.product R (GaussianTaylorSplitCore.degree P B) w ≐
      GaussianRationalReconstruction.product R (LeanProofs.IPRA.Foundations.SequenceComposition.length R) w := by
    ipra_congr (GaussianRationalReconstruction.product (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl R,count.eqSymm,.eqRefl w]
  exact lower_congr ((returned_product_evaluation P B k w ok).eqTrans (qmul_congr (.eqRefl _) e))
    (.eqRefl _) (.eqRefl _) (split_lower q J L S H i j hq hL hS hleft hright hj hH)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightStripSplitMargin
