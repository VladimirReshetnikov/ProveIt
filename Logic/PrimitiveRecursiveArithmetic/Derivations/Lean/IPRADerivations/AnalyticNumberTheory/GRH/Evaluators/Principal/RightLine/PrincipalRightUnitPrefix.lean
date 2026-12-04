import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.PrincipalPoleContourGuards
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightStripSplitMargin

/-! The scheduled right value divided by its physical pole factor agrees with the original unit-character prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightUnitPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code eval_re_code eval_im_code)
open ComplexQuarticVariation (weightedPhase)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalHorner (evaluate qadd qmul canonical_unique qmul_canonical positive_product)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalLowerBounds (inverse_bound lower_congr reciprocal_identity_of_lower)
open GaussianRationalMetric (distanceBounded qnegative qnegative_canonical qnegative_represents qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr reciprocal)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel qmul_congr qsub_congr)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianRootAlgebra (equal equal_of_values re_neg im_neg)
open GaussianRootSchedule (binaryLength)
open PrincipalPoleContourGuards (pole pole_represents)
open PrincipalRawRightStripMargin (boundary_decay)
open PrincipalRawRightStripReport (original_precision pole_multiplier_lower)
open PrincipalRightStripSplitMargin (activeRightSample strip_evaluator_data)
open PrincipalTaylorActiveAgreement (sampling_denominator)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorOuterRows (samplingClock)
open PrincipalTaylorPoleCorrection (boundaryValue)
open PrincipalTaylorPrescribedAgreement (workingPrecision)
open PrincipalTaylorPrescribedBudget (activeShell prescribedStage suffixPrecision)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (anchor_positive)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterPrunedSampling (inputPrecision shortCutoff)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedWideVertexAgreement (query_eq_vertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cutoff (q J L : PTm n) : PTm n :=
  let k := prescribedStage q J L
  shortCutoff q (activeShell q J (workingPrecision q J k) k)

/-- The unregularized prefix with exactly the phases, weights and coprime bits of the original active sample. -/
def unitPrefix (q J L S H i j : PTm n) : PTm n :=
  let k := prescribedStage q J L
  let s := workingPrecision q J k
  let t := activeShell q J s k
  let N := cutoff q J L
  let p := inputPrecision s N
  let K := samplingClock q J k (binaryLength q+two*t) p S
  rawHead N q K p i S j (S*H) S

theorem cutoff_pays_report (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 16*resolutionT q L (J+num 8)) (cutoff q J L) := by
  let k := prescribedStage q J L
  let s := workingPrecision q J k
  let r := suffixPrecision q J s k
  let t := activeShell q J s k
  let D := resolutionT q L (J+num 8)
  have hk := (original_precision q J L hq).andE₁
  have hkr : Γ ⊢[PRAAx] le k r := le_trans (le_add_right _ _) (le_add_right _ _)
  have h₁ : Γ ⊢[PRAAx] le one r := le_trans (le_trans (Common.one_le_succ (num 6)) hk) hkr
  have stage : Γ ⊢[PRAAx] le (succ k) (two*t) := by
    have h := add_le_add₂ hkr h₁
    dsimp only [t,activeShell]
    ipra_le sl h + 8*sl (zero_le r)
  have read : Γ ⊢[PRAAx] unit (succ k) ≐ num 16*D :=
    (pw_succ two k).eqTrans ((congrMul (sampling_denominator q J L) (.eqRefl two)).eqTrans (by ipra_ring))
  exact le_trans (le_congr read (.eqRefl _) (unit_monotone stage))
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (two*t)) hq))

private theorem negative_pole (J : PTm n) :
    Γ ⊢[PRAAx] qnegative (pole J) ≐ radiusPoint (monus (anchor J) one) one := by
  let P := code (⟨one,one*anchor J⟩ : ZT n) (⟨zero,zero⟩ : ZT n)
  let A := monus (anchor J) one
  let Q := radiusNumerator A
  have hA := natEq (eq_add_of_le (anchor_positive (Γ := Γ) J))
  have e : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.neg P) Q := by
    apply equal_of_values
    · rw [re_neg]
      dsimp only [P,Q,radiusNumerator]
      rw [eval_re_code,eval_re_code]
      simp only [ZT.toZ,ZT.ofNat]
      dsimp only [A]
      ipra_simps
      linear_combination hA
    · rw [im_neg]
      dsimp only [P,Q,radiusNumerator]
      rw [eval_im_code,eval_im_code]
      simp only [ZT.toZ,ZT.ofNat]
      ipra_simps
      ring
  exact canonical_unique _ _ Q one (qnegative_canonical _) (GaussianRationalHorner.ofGaussian_canonical Q one (le_refl one))
    (le_refl one)
    (GaussianRationalHorner.represents_congr (.eqRefl _) e (.eqRefl _)
      (qnegative_represents _ P one (pole_represents J)))
    (radius_represents A one (le_refl one))

/-- The affine multiplier of the raw principal prefix uses exactly the pole occurrence removed from the right quotient. -/
theorem pole_difference (J z : PTm n) :
    Γ ⊢[PRAAx] qsub z (pole J) ≐ qadd (radiusPoint (monus (anchor J) one) one) z :=
  (qadd_congr (.eqRefl z) (negative_pole J)).eqTrans (qadd_commutative _ _)

theorem raw_against_unit_product (q J L S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) (hi : Γ ⊢[PRAAx] le (two*S) i) :
    let z := centeredVertex J S H i j
    Γ ⊢[PRAAx] distanceBounded (activeRightSample q J L S H i j)
      (qmul (qsub z (pole J)) (unitPrefix q J L S H i j)) (num 65) (num 64*cutoff q J L) := by
  intro z
  let x := centeredQuery J i S j (S*H) S
  let U := unitPrefix q J L S H i j
  let N := cutoff q J L
  let k := prescribedStage q J L
  let s := workingPrecision q J k
  let t := activeShell q J s k
  let p := inputPrecision s N
  let K := samplingClock q J k (binaryLength q+two*t) p S
  let a := radiusPoint (monus (anchor J) one) one
  let b := boundaryValue q N (weightedPhase K p i S j (S*H) S N)
  have hp : Γ ⊢[PRAAx] le (num 7) p :=
    le_trans (original_precision q J L hq).andE₁ (le_trans (le_add_right _ _) (le_add_right _ _))
  have hN : Γ ⊢[PRAAx] le one N :=
    le_trans (positive_product _ _ (Common.one_le_succ (num 15)) (unit_positive _))
      (cutoff_pays_report q J L hq)
  have multiplier : Γ ⊢[PRAAx] qsub z (pole J) ≐ qadd a x :=
    (pole_difference J z).eqTrans (qadd_congr (.eqRefl a) (query_eq_vertex J S H i j hS).eqSymm)
  have product : Γ ⊢[PRAAx] qmul (qsub z (pole J)) U ≐ qadd (qmul a U) (qmul x U) :=
    (qmul_congr multiplier (.eqRefl U)).eqTrans
      ((qmul_commutative _ _).eqTrans ((qmul_add _ _ _).eqTrans
        (qadd_congr (qmul_commutative _ _) (qmul_commutative _ _))))
  let v := qadd (qmul a U) (qmul x U)
  have hb : Γ ⊢[PRAAx] GaussianRationalHorner.canonical b := qmul_canonical _ _
  have read : Γ ⊢[PRAAx] qsub (activeRightSample q J L S H i j)
      (qmul (qsub z (pole J)) U) ≐ b :=
    (qsub_congr (.eqRefl (qadd v b)) product).eqTrans (qadd_sub_cancel v b hb)
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (boundary_decay N q K p i S j (S*H) S hq hN hp hS hi hS)

/-- On the original right strip the scheduled value divided by the fixed pole factor agrees with its literal unit-character prefix. -/
theorem scheduled_value_divided_against_unit (q J L S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hi : Γ ⊢[PRAAx] le (two*S) i)
    (hi' : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let t := reportSplitStage q J L
    let z := centeredVertex J S H i j
    Γ ⊢[PRAAx] distanceBounded
      (qmul (reciprocal (qsub z (pole J))) (evaluate (source q J (succ t)) z))
      (unitPrefix q J L S H i j) (num 9) (num 16*resolutionT q L (J+num 8)) := by
  intro t z
  let D := num 16*resolutionT q L (J+num 8)
  let N := cutoff q J L
  let B := num 64*N
  let M := qsub z (pole J)
  let R := activeRightSample q J L S H i j
  let U := unitPrefix q J L S H i j
  have hM := lower_congr (pole_difference J z).eqSymm (.eqRefl _) (.eqRefl _)
    (pole_multiplier_lower J S H i j hS hi)
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ (Common.one_le_succ (num 15)) (unit_positive _)
  have hN := cutoff_pays_report q J L hq
  have hB : Γ ⊢[PRAAx] le one B :=
    positive_product _ _ (Common.one_le_succ (num 63)) (le_trans hD hN)
  have pay : Γ ⊢[PRAAx] le (num 65*D) (two*B) :=
    le_congr (.eqRefl _) (by unfold B; ipra_ring)
      (Common.mul_le_mul (show Γ ⊢[PRAAx] le (num 65) (two*num 64) from le_of_eq_add
        (d := num 63) (by ipra_ring)) hN)
  have raw := distance_radius_mono R (qmul M U) (num 65) B two D hB hD pay
    (raw_against_unit_product q J L S H i j hq hS hi)
  have src := (strip_evaluator_data q J L S H i j hq hL hS hi hi' hj hH).andE₁
  have rate := distance_triangle_same _ _ _ (num 7) two D hD
    (distance_symmetric _ _ _ _ hD src) raw
  have invert := (qmul_commutative (reciprocal M) M).eqTrans
    (reciprocal_identity_of_lower M one one (le_refl one) (le_refl one) hM)
  have hU : Γ ⊢[PRAAx] GaussianRationalHorner.canonical U := sum_canonical _ _ _
  exact distance_congr (.eqRefl _) (qmul_roundtrip _ _ _ invert hU)
    (by ipra_ring) (.eqRefl _)
    (distance_mul_left_one hD (inverse_bound M one one (le_refl one) (le_refl one) hM) rate)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightUnitPrefix
