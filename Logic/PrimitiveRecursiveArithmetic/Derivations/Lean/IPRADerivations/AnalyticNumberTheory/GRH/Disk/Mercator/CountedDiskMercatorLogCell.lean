import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorCell
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorLogStep

/-! # A common finite increment for the scalar logarithm and the real Mercator sum -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorLogCell

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical qadd qmul qzero qadd_canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub qnormSq)
open GaussianRationalSyntheticDivision (qone qadd_sub_cancel qadd_congr qsub_congr qmul_congr)
open GaussianReciprocalHorner (qadd_commutative qsub_add_cancel)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalLowerBounds (lower)
open GaussianRationalDistanceOrder (distance_congr distance_radius_scale distance_symmetric distance_triangle_same)
open GaussianGammaRealValues (projection projection_distance)
open RationalGaussianEmbedding (embed embed_canonical embed_add embed_multiply)
open RationalGaussianRealPart (embed_congr real_add)
open GaussianEuclideanDistanceName renaming fraction → scalarFraction
open GaussianPositiveRationalLogarithm (fraction sample)
open GaussianPositiveRationalLogarithmSignedIncrement (observed budget)
open GaussianCoefficientNameBounds (unit unit_positive)
open CountedDiskMercatorRadialStep (relativeStep relative_bound)
open CountedDiskMercatorLogStep (correction normNum normDen paid_norm_log_step)
open CountedDiskMercatorCell (degree quadraticConstant mercator_increment)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def realTwice (q : PTm n) : PTm n := qmul (embed (scalarFraction two one)) (projection q)
ipra_subst realTwice [GaussianGammaRealValues.subst_projection]

private theorem two_bound : Γ ⊢[PRAAx] bounded (embed (scalarFraction two one) : PTm n) two one := by
  have read := GaussianStirlingOddCoefficients.fraction_embed (Γ := Γ) two one (le_refl _)
  refine bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) ?_
  let a : PTm n := ComplexLogarithmRemainder.scale two ComplexLogarithmRemainder.oneCode
  have norm := (ComplexLogarithmRemainder.normSq_scale (Γ := Γ) two ComplexLogarithmRemainder.oneCode).eqTrans
    (congrMul (.eqRefl (two*two)) ComplexLogarithmRemainder.normSq_one)
  have clear : Γ ⊢[PRAAx] le ((one*one)*ComplexLogarithmRemainder.normSq a) ((two*two)*(one*one)) :=
    le_congr ((congrMul (.eqRefl _) norm).eqTrans (by ipra_ring)).eqSymm (.eqRefl _) (le_refl _)
  exact GaussianRationalMetric.bounded_of_cleared (fraction two one) a one two one (le_refl _) (le_refl _)
    (GaussianRationalHorner.ofGaussian_represents a one (le_refl _)) clear

theorem real_twice_distance (a b A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] distanceBounded a b A B) : Γ ⊢[PRAAx]
    distanceBounded (realTwice a) (realTwice b) (two*A) B :=
  GaussianRationalRoundedPower.distance_mul_left_one hB two_bound (projection_distance a b A B hB h)

theorem real_twice_add (a b : PTm n) : Γ ⊢[PRAAx]
    realTwice (qadd a b) ≐ qadd (realTwice a) (realTwice b) := by
  have h : Γ ⊢[PRAAx] projection (qadd a b) ≐ qadd (projection a) (projection b) :=
    (embed_congr (real_add a b)).eqTrans (embed_add (fstT a) (fstT b))
  exact (qmul_congr (.eqRefl _) h).eqTrans (GaussianRationalCoefficientScaling.qmul_add _ _ _)

theorem real_twice_sub (a b : PTm n) (ha : Γ ⊢[PRAAx] canonical a) : Γ ⊢[PRAAx]
    realTwice (qsub a b) ≐ qsub (realTwice a) (realTwice b) := by
  have input : Γ ⊢[PRAAx] qadd (qsub a b) b ≐ a :=
    (qadd_commutative _ _).eqTrans (GaussianRationalLinearProduct.add_sub_right b a ha)
  have read : Γ ⊢[PRAAx] realTwice (qadd (qsub a b) b) ≐ realTwice a :=
    qmul_congr (.eqRefl _) (embed_congr (congrFst input))
  exact (qsub_add_cancel (realTwice (qsub a b)) (realTwice b) (GaussianRationalHorner.qmul_canonical _ _)).eqSymm.eqTrans
    (qsub_congr ((real_twice_add _ _).eqSymm.eqTrans read) (.eqRefl _))

private theorem correction_difference (q h : PTm n) : Γ ⊢[PRAAx]
    qsub (embed (correction q h)) (realTwice (relativeStep q h)) ≐
      GaussianRationalNormSquareTransport.value (relativeStep q h) := by
  let u := relativeStep q h
  let t := realTwice u
  let N := embed (qnormSq u)
  let c := scalarFraction (two : PTm n) one
  have read : Γ ⊢[PRAAx] embed (correction q h) ≐ qadd t N :=
    (embed_add (RationalArithmetic.multiply c (fstT u)) (qnormSq u)).eqTrans
      (qadd_congr (embed_multiply c (fstT u)) (.eqRefl N))
  exact (qsub_congr read (.eqRefl _)).eqTrans
    ((qadd_sub_cancel t N (embed_canonical _)).eqTrans
      (GaussianRationalNormSquareTransport.actual_squared_norm u).eqSymm)

theorem correction_error (q h D A B : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] lower q one D) (hh : Γ ⊢[PRAAx] bounded h A B) : Γ ⊢[PRAAx]
    distanceBounded (embed (correction q h)) (realTwice (relativeStep q h)) ((D*A)*(D*A)) (B*B) := by
  let u := relativeStep q h
  have hu : Γ ⊢[PRAAx] bounded u (D*A) B :=
    bound_congr (.eqRefl _) (.eqRefl _) (one_mul _) (relative_bound q h A B one D hB (le_refl _) hD hq hh)
  exact bound_congr (correction_difference q h).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product _ _ _ _ _ _ hB hB hu (GaussianRationalConjugation.point_bound u _ _ hB hu))

def logError (D A B p : PTm n) : PTm n :=
  budget p p (D*D) (num 4*A) B (one+two)+((D*A)*(D*A))*(unit p*unit p)

def comparisonError (D k p A B : PTm n) : PTm n :=
  logError D A B p*unit k+(two*(quadraticConstant D k*A*A*unit k+A*B))*(unit p*unit p)

def comparisonDen (B k p : PTm n) : PTm n :=
  (B*B)*(unit p*unit p)*unit k

ipra_subst logError [GaussianPositiveRationalLogarithmSignedIncrement.budget]
ipra_subst comparisonError
ipra_subst comparisonDen

/-- The actual scalar log observation and twice the real Mercator increment
share one uniform cell bound. Both are differences of endpoint samples. -/
theorem compare_increment (D k p w h A B : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hw : Γ ⊢[PRAAx] canonical w) (hhc : Γ ⊢[PRAAx] canonical h)
    (ha : Γ ⊢[PRAAx] lower (qadd qone w) one D)
    (ha' : Γ ⊢[PRAAx] lower (qadd (qadd qone w) h) one D)
    (hb : Γ ⊢[PRAAx] bounded w (pred D) D) (ht : Γ ⊢[PRAAx] bounded w one one)
    (hx : Γ ⊢[PRAAx] bounded (qadd w h) one one) (hh : Γ ⊢[PRAAx] bounded h A B)
    (hupper : Γ ⊢[PRAAx] bounded (qadd qone w) two one)
    (hupper' : Γ ⊢[PRAAx] bounded (qadd (qadd qone w) h) two one) : Γ ⊢[PRAAx]
    distanceBounded
      (observed p p (normNum (qadd qone w)) (normDen (qadd qone w))
        (normNum (qadd (qadd qone w) h)) (normDen (qadd (qadd qone w) h)))
      (realTwice (qsub (GaussianFiniteLogarithmPolynomial.value (degree D k) (qadd w h))
        (GaussianFiniteLogarithmPolynomial.value (degree D k) w)))
      (comparisonError D k p A B) (comparisonDen B k p) := by
  let q := qadd qone w
  let u := relativeStep q h
  let r := realTwice u
  let t := qsub (GaussianFiniteLogarithmPolynomial.value (degree D k) (qadd w h))
    (GaussianFiniteLogarithmPolynomial.value (degree D k) w)
  let J := unit p*unit p
  let K := unit k
  let M := B*B
  let L := observed p p (normNum q) (normDen q) (normNum (qadd q h)) (normDen (qadd q h))
  have hJJ : Γ ⊢[PRAAx] le one J :=
    positive_product _ _ (unit_positive p) (unit_positive p)
  have hK := unit_positive (Γ := Γ) k
  have hM := positive_product _ _ hB hB
  have hMJ := positive_product _ _ hM hJJ
  have hMK := positive_product _ _ hM hK
  have hMJK := positive_product _ _ hMJ hK
  have original := paid_norm_log_step p p q h A B D (qadd_canonical _ _) hhc hB hD hupper hupper' ha ha' hh
  have correction := distance_radius_scale hM hJJ (correction_error q h D A B hD hB ha hh)
  have logSide : Γ ⊢[PRAAx] distanceBounded L r (logError D A B p) (M*J) :=
    distance_triangle_same _ _ _ _ _ _ hMJ original correction
  have raw := mercator_increment D k w h A B hD hB hw ha hb ht hx hh
  have realSide := real_twice_distance t u _ _ hMK raw
  have fixed := distance_symmetric (realTwice t) r _ _ hMK realSide
  have second := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (show Γ ⊢[PRAAx] (M*K)*J ≐ M*J*K by ipra_ring) (distance_radius_scale hMK hJJ fixed)
  exact distance_triangle_same _ _ _ _ _ _ hMJK (distance_radius_scale hMJ hK logSide) second

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorLogCell
