import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalMeanFreeTable
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRealLogStep
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRealWeightAgreement

/-! A first-order real difference estimate for the original right-strip weights. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRealWeightDifference

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticVariation (weight)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianFastValueCut (distance_difference_same)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_data_congr cross_diagonal_at)
open GaussianNamedSmallPerturbationTransport (product_at productClock)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same distance_radius_scale distance_symmetric distance_triangle_same)
open GaussianRationalHorner (positive_product qadd qmul qmul_canonical ofGaussian_canonical)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (qone)
open GaussianRationalRoundedPower (distance_mul_left multiply_distance_bound)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_one_right)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open PrincipalMeanFreeTable (natural_radius)
open PrincipalRightRealLogStep (logStep log_step_bound real_step_linear_later)
open RawCharacterNamedAnchorExponential (nameF data inversePower anchor_exponential anchor_factorization)
open RawCharacterNamedRationalPower (weightCoordinate weightSample)
open RawCharacterRealWeightAgreement (rawClock raw_weight_against_later)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Pay the original weight clock for both the integral anchor and the refined real query. -/
def weightFloor (p S D : PTm n) : PTm n := maximum (rawClock p one) (rawClock p (S*D))

ipra_subst weightFloor [RawCharacterRealWeightAgreement.rawClock,RawCharacterRealWeightAgreement.comparisonBit,one,PTm.subst_succ,PTm.subst_zero]

private theorem real_coordinate_shift (S D : PTm n) (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D) :
    let T := S*D
    Γ ⊢[PRAAx] qadd (naturalPoint two) (radiusPoint one D) ≐ weightCoordinate (two*T+S) T := by
  intro T
  have hT := positive_product S D hS hD
  have base : Γ ⊢[PRAAx] radiusPoint (two*T) T ≐ naturalPoint two :=
    (radius_congr (.eqRefl _) (one_mul T).eqSymm).eqTrans
      ((radius_rescale two one T (le_refl one) hT).eqTrans (natural_radius two).eqSymm)
  have next : Γ ⊢[PRAAx] radiusPoint S T ≐ radiusPoint one D :=
    (radius_congr (one_mul S).eqSymm (mul_comm S D)).eqTrans (radius_rescale one D S hD hS)
  exact (qadd_congr base.eqSymm next.eqSymm).eqTrans (radius_add_same _ _ _ hT)

private theorem weight_against_named_sample (K p N a b : PTm n) {f : PR 2} {x v : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K)
    (hcross : Γ ⊢[PRAAx] crossEquivalent nameF f (data N (weightCoordinate a b)) x)
    (read : Γ ⊢[PRAAx] ap2 f p x ≐ v) :
    Γ ⊢[PRAAx] distanceBounded (weight K a b N) v (num 5) (unit p) := by
  have close := distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) (cross_diagonal_at p hcross)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p)
      (raw_weight_against_later p p K N a b hN hb (le_refl p) hK) close)

private theorem anchor_weight (K p N : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hK : Γ ⊢[PRAAx] le (rawClock p one) K) :
    Γ ⊢[PRAAx] distanceBounded (weight K two one N) (inversePower two N) (num 5) (unit p) := by
  have e : Γ ⊢[PRAAx] data N (naturalPoint two) ≐ data N (weightCoordinate two one) := by
    change Γ ⊢[PRAAx] data N (naturalPoint two) ≐ data N (radiusPoint two one)
    ipra_congr (data (var 0) (var 1) : PTm 2) with [.eqRefl N,natural_radius two]
  exact weight_against_named_sample K p N two one hN (le_refl one) hK
    (cross_data_congr _ _ _ _ _ _ e (.eqRefl _) (anchor_exponential N two hN))
    (constant_at p (inversePower two N))

private def correctionClock (p N D : PTm n) : PTm n :=
  productClock constantF nameF (inversePower two N) (data N (radiusPoint one D)) p

private theorem forward_weight (K p N S D : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (hK : Γ ⊢[PRAAx] le (rawClock p (S*D)) K) :
    let T := S*D
    Γ ⊢[PRAAx] distanceBounded (weight K (two*T+S) T N)
      (qmul (inversePower two N) (weightSample (correctionClock p N D) N one D)) (num 5) (unit p) := by
  intro T
  let a : PTm n := naturalPoint two
  let x := weightCoordinate (two*T+S) T
  let v := radiusPoint one D
  let R := inversePower two N
  let z := data N v
  let w := data N (qsub x a)
  let e := correctionClock p N D
  have hT := positive_product S D hS hD
  have hx : Γ ⊢[PRAAx] GaussianRationalHorner.canonical x := ofGaussian_canonical _ _ hT
  have hm : Γ ⊢[PRAAx] qsub x a ≐ v :=
    (qsub_congr (real_coordinate_shift S D hS hD).eqSymm (.eqRefl a)).eqTrans
      (qadd_sub_cancel a v (ofGaussian_canonical _ _ hD))
  have sz : Γ ⊢[PRAAx] w ≐ z := by
    ipra_congr (data (var 0) (var 1) : PTm 2) with [.eqRefl N,hm]
  have moved : Γ ⊢[PRAAx] multiplyData constantF nameF R w ≐ multiplyData constantF nameF R z := by
    ipra_congr (multiplyData constantF nameF (var 0) (var 1) : PTm 2) with [.eqRefl R,sz]
  have hcross : Γ ⊢[PRAAx] crossEquivalent nameF (multiplyF constantF nameF)
      (data N x) (multiplyData constantF nameF R z) :=
    cross_data_congr _ _ _ _ _ _ (.eqRefl _) moved (anchor_factorization N two x hN hx)
  have read : Γ ⊢[PRAAx] ap2 (multiplyF constantF nameF) p (multiplyData constantF nameF R z) ≐
      qmul R (weightSample e N one D) :=
    (product_at constantF nameF R z p).eqTrans (qmul_congr (constant_at e R) (.eqRefl _))
  exact weight_against_named_sample K p N (two*T+S) T hN hT hK hcross read

/-- The original real forward difference of the two weights is the
negative log step times the unshifted weight, with a reciprocal-square quadratic error. -/
theorem real_weight_forward (K p N S D B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le N (unit B)) (hBD : Γ ⊢[PRAAx] le B D)
    (hK : Γ ⊢[PRAAx] le (weightFloor p S D) K) :
    let T := S*D
    let A := (D*D)*pw N two
    Γ ⊢[PRAAx] distanceBounded (qsub (weight K (two*T+S) T N) (weight K two one N))
      (qmul (weight K two one N) (logStep p N D))
      ((B*B)*unit p+num 29*A) (A*unit p) := by
  intro T A
  let V := weight K (two*T+S) T N
  let W := weight K two one N
  let R := inversePower two N
  let P := pw N two
  let Q := logStep p N D
  let DD := D*D
  let U := unit p
  let e := correctionClock p N D
  let E := weightSample e N one D
  have hP : Γ ⊢[PRAAx] le one P := pw_one_le hN two
  have hDD := positive_product D D hD hD
  have hA : Γ ⊢[PRAAx] le one A := positive_product _ _ hDD hP
  have hU := unit_positive (Γ := Γ) p
  have hAU := positive_product _ _ hA hU
  have liftClockError {u v C : PTm n} (near : Γ ⊢[PRAAx] distanceBounded u v C U) :
      Γ ⊢[PRAAx] distanceBounded u v (C*A) (A*U) :=
    distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm U A) (distance_radius_scale hU hA near)
  have hK₀ := le_trans (maximum_left (Γ := Γ) (rawClock p one) (rawClock p T)) hK
  have hK₁ := le_trans (maximum_right (Γ := Γ) (rawClock p one) (rawClock p T)) hK
  have hR : Γ ⊢[PRAAx] bounded R one P := radius_bounded one P hP
  have he : Γ ⊢[PRAAx] le p e := le_add_right _ _
  have linear := distance_mul_left hP (positive_product _ _ hDD hU) hR
    (real_step_linear_later p e N D B hN hD hB hBD he)
  have forward := forward_weight K p N S D hN hS hD hK₁
  have estimate : Γ ⊢[PRAAx] distanceBounded V (qadd R (qmul R Q))
      (num 5*A+((B*B)*U+num 14*DD)) (A*U) := by
    have expand := (qmul_add R qone Q).eqTrans
      (qadd_congr (qmul_one_right R (ofGaussian_canonical _ _ hP)) (.eqRefl _))
    exact distance_triangle_same _ _ _ _ _ _ hAU (liftClockError forward)
      (distance_congr (.eqRefl _) expand (one_mul _) (by dsimp only [A,DD,P]; ipra_ring) linear)
  have base := anchor_weight K p N hN hK₀
  have diff := distance_difference_same V W (qadd R (qmul R Q)) R _ _ (A*U) hAU estimate (liftClockError base)
  have normalized := distance_congr (.eqRefl _) (qadd_sub_cancel R (qmul R Q) (qmul_canonical _ _))
    (.eqRefl _) (.eqRefl _) diff
  have hQ : Γ ⊢[PRAAx] bounded Q one one :=
    bounded_radius_mono _ _ _ _ _ hD (le_refl one)
      (le_congr (Common.mul_one_right B).eqSymm (one_mul D).eqSymm hBD) (log_step_bound p N D B hN hD hB)
  have back := distance_symmetric _ _ _ _ hU base
  have reverse := distance_congr (qmul_commutative _ _) (qmul_commutative _ _)
    (.eqRefl _) (.eqRefl _) (multiply_distance_bound Q R W (num 5) U hU hQ back)
  have total := distance_triangle_same _ _ _ _ _ _ hAU normalized (liftClockError reverse)
  have enough : Γ ⊢[PRAAx] le DD A :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left DD hP)
  exact distance_radius_mono_same hAU (le_congr (by ipra_ring) (by ipra_ring)
    (add_le_add_right ((B*B)*U+num 15*A) (mul_le_mul_left (num 14) enough))) total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRealWeightDifference
