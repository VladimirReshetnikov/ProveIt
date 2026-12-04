import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRadiusMark
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalReflectedCenter

/-! Affine logarithm slopes on the actual selected horizontal disk. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskSlopes

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner
  (ofGaussian ofGaussian_represents ofGaussian_canonical qadd qmul qmul_represents qmul_canonical canonical
    positive_product represents represents_congr canonical_unique)
open GaussianRationalMetric (bounded qsub qnormSq qnegative qnegative_canonical)
open GaussianRationalReciprocal
  (qone reciprocal conjugate norm_conjugate qone_represents_scaled re_conjugate im_conjugate)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_numerator_norm)
open GaussianRootAlgebra (equal equal_of_values re_mul im_mul re_scale im_scale re_one im_one)
open ComplexLogarithmRemainder (normSq normSq_mul normSq_scale normSq_eval mul scale oneCode)
open GaussianRationalConjugation (point point_represents point_negative point_canonical)
open GaussianRationalSyntheticDivision (qone_canonical qmul_congr qadd_congr qsub_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open CountedDiskMercatorFactor (unitDenominator radius_of_strict common_radius)
open RetainedHorizontalCostDiskMask (center radiusDenominator diskBit clearedDistanceSquare clearedRadiusSquare)
open RetainedRadiusMark (radiusMark radius_mark_partition_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianEuclideanDistanceName (fraction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The negative of the root coordinate in the actual selected disk.
With this sign the original linear factor is `ξ+v`. -/
def displacement (J R a r : PTm n) (top : Bool) : PTm n :=
  qmul (radiusPoint (radiusDenominator R) (RetainedHorizontalCostDiskMask.radiusNumerator R a))
    (qsub (center J top) r)

def numerator (J R r : PTm n) (top : Bool) : PTm n :=
  mul (radiusNumerator (radiusDenominator R)) (rawGaussian (qsub (center J top) r))

def denominator (J R a r : PTm n) (top : Bool) : PTm n :=
  RetainedHorizontalCostDiskMask.radiusNumerator R a*rawDen (qsub (center J top) r)

private theorem radius_numerator_positive (R a : PTm n) :
    Γ ⊢[PRAAx] le one (RetainedHorizontalCostDiskMask.radiusNumerator R a) :=
  le_add_left _ _

theorem denominator_positive (J R a r : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] le one (denominator J R a r top) :=
  positive_product _ _ (radius_numerator_positive R a) (raw_den_positive (qsub (center J top) r))

theorem displacement_represents (J R a r : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] represents (displacement J R a r top) (numerator J R r top) (denominator J R a r top) :=
  qmul_represents _ _ _ _ _ _ (radius_numerator_positive R a) (raw_den_positive (qsub (center J top) r))
    (radius_represents _ _ (radius_numerator_positive R a)) (raw_represents _)

theorem displacement_square (J R r : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] normSq (numerator J R r top) ≐ clearedDistanceSquare J R r top :=
  (normSq_mul _ _).eqTrans
    (congrMul (radius_numerator_norm (radiusDenominator R)) (.eqRefl _))

theorem denominator_square (J R a r : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] denominator J R a r top * denominator J R a r top ≐ clearedRadiusSquare J R a r top := by
  dsimp only [denominator, clearedRadiusSquare]
  ipra_ring

def insideSlope (J R a r : PTm n) (top : Bool) : PTm n := point (displacement J R a r top)

/-- Compute the exterior reciprocal using the same cleared Gaussian
coordinates as the original strict comparison. -/
def outsideSlope (J R a r : PTm n) (top : Bool) : PTm n :=
  let g := numerator J R r top
  let E := denominator J R a r top
  ofGaussian (scale E (conjugate g)) (normSq g)

def slope (J R a r : PTm n) (top : Bool) : PTm n :=
  RationalArithmetic.select (diskBit J R a r top) (outsideSlope J R a r top) (insideSlope J R a r top)

def slopeDenominator (J R a r : PTm n) (top : Bool) : PTm n :=
  unitDenominator (denominator J R a r top)+unitDenominator (normSq (numerator J R r top))

@[simp] theorem subst_slopeDenominator {m : ℕ} (σ : Fin n → PTm m) (J R a r : PTm n) (top : Bool) :
    Syn.subst σ (slopeDenominator J R a r top) =
      slopeDenominator (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ a) (Syn.subst σ r) top := by
  simp [slopeDenominator, unitDenominator, denominator, numerator, radiusNumerator]

@[simp] theorem subst_slope {m : ℕ} (σ : Fin n → PTm m) (J R a r : PTm n) (top : Bool) :
    Syn.subst σ (slope J R a r top) = slope (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ a) (Syn.subst σ r) top := by
  simp [slope, insideSlope, outsideSlope, displacement, denominator, numerator, radiusNumerator, radiusPoint]

theorem slope_denominator_positive (J R a r : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] le one (slopeDenominator J R a r top) := by
  let E := denominator J R a r top
  have hE := denominator_positive (Γ := Γ) J R a r top
  exact le_trans (positive_product two (E*E) Common.one_le_two (positive_product E E hE hE))
    (le_add_right _ _)

theorem inside_slope_radius (J R a r : PTm n) (top : Bool)
    (h : Γ ⊢[PRAAx] lt (clearedDistanceSquare J R r top) (clearedRadiusSquare J R a r top)) :
    Γ ⊢[PRAAx] bounded (insideSlope J R a r top)
      (pred (slopeDenominator J R a r top)) (slopeDenominator J R a r top) := by
  let g := numerator J R r top
  let E := denominator J R a r top
  let S := insideSlope J R a r top
  have hE := denominator_positive (Γ := Γ) J R a r top
  have below : Γ ⊢[PRAAx] lt (normSq (conjugate g)) (E*E) :=
    lt_congr ((norm_conjugate g).eqTrans (displacement_square J R r top)).eqSymm
      (denominator_square J R a r top).eqSymm h
  have integral := radius_of_strict S (conjugate g) E hE
    (point_represents _ _ _ hE (displacement_represents J R a r top)) below
  exact common_radius _ _ _ _ integral.andE₁ (le_add_right _ _) integral.andE₂.andE₁ integral.andE₂.andE₂

theorem outside_norm_positive (J R a r : PTm n) (top : Bool)
    (h : Γ ⊢[PRAAx] lt (clearedRadiusSquare J R a r top) (clearedDistanceSquare J R r top)) :
    Γ ⊢[PRAAx] le one (normSq (numerator J R r top)) := by
  let E := denominator J R a r top
  have hE := denominator_positive (Γ := Γ) J R a r top
  have outside : Γ ⊢[PRAAx] lt (E*E) (normSq (numerator J R r top)) :=
    lt_congr (denominator_square J R a r top).eqSymm (displacement_square J R r top).eqSymm h
  exact le_trans (positive_product E E hE hE) (le_of_lt outside)

theorem outside_slope_radius (J R a r : PTm n) (top : Bool)
    (h : Γ ⊢[PRAAx] lt (clearedRadiusSquare J R a r top) (clearedDistanceSquare J R r top)) :
    Γ ⊢[PRAAx] bounded (outsideSlope J R a r top)
      (pred (slopeDenominator J R a r top)) (slopeDenominator J R a r top) := by
  let g := numerator J R r top
  let E := denominator J R a r top
  let M := normSq g
  let v := scale E (conjugate g)
  have hM := outside_norm_positive J R a r top h
  have cut : Γ ⊢[PRAAx] lt (E*E) M :=
    lt_congr (denominator_square J R a r top).eqSymm (displacement_square J R r top).eqSymm h
  have norm : Γ ⊢[PRAAx] normSq v ≐ (E*E)*M :=
    (normSq_scale E (conjugate g)).eqTrans (congrMul (.eqRefl _) (norm_conjugate g))
  have gap : Γ ⊢[PRAAx] lt (normSq v) (M*M) :=
    lt_congr norm.eqSymm (.eqRefl _) (Order.mul_lt_mul_right hM cut)
  have integral := radius_of_strict (outsideSlope J R a r top) v M hM (ofGaussian_represents v M hM) gap
  exact common_radius _ _ _ _ integral.andE₁ (le_add_left _ _) integral.andE₂.andE₁ integral.andE₂.andE₂

/-- The original live root and the original computed mask supply a
strict affine logarithm radius in either branch. -/
theorem computed_slope_bound (J R i : PTm n) (top : Bool)
    (hi : Γ ⊢[PRAAx] lt i (length R)) :
    let a := radiusMark J R top
    let r := entry R i
    let B := slopeDenominator J R a r top
    Γ ⊢[PRAAx] bounded (slope J R a r top) (pred B) B := by
  let a := radiusMark J R top
  let r := entry R i
  refine .orE (radius_mark_partition_at J R i top hi) ?_ ?_
  · let F := diskBit J R a r top ≐ one ⋏ lt (clearedDistanceSquare J R r top) (clearedRadiusSquare J R a r top)
    have fs : F :: Γ ⊢[PRAAx] F := Prf.hyp0
    have read := RationalArithmetic.select_one (diskBit J R a r top)
      (outsideSlope J R a r top) (insideSlope J R a r top) fs.andE₁
    exact GaussianRationalReciprocal.bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (inside_slope_radius J R a r top fs.andE₂)
  · let F := diskBit J R a r top ≐ zero ⋏ lt (clearedRadiusSquare J R a r top) (clearedDistanceSquare J R r top)
    have fs : F :: Γ ⊢[PRAAx] F := Prf.hyp0
    have read := RationalArithmetic.select_zero (diskBit J R a r top)
      (outsideSlope J R a r top) (insideSlope J R a r top) fs.andE₁
    exact GaussianRationalReciprocal.bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (outside_slope_radius J R a r top fs.andE₂)

def affine (s ξ : PTm n) : PTm n := qadd qone (qmul s ξ)

/-- The chosen exterior slope is the exact inverse of its normalized
displacement, with both codes made from the original disk. -/
theorem outside_inverse (J R a r : PTm n) (top : Bool)
    (h : Γ ⊢[PRAAx] lt (clearedRadiusSquare J R a r top) (clearedDistanceSquare J R r top)) :
    Γ ⊢[PRAAx] qmul (displacement J R a r top) (outsideSlope J R a r top) ≐ qone := by
  let g := numerator J R r top
  let E := denominator J R a r top
  let M := normSq g
  let z := displacement J R a r top
  let s := outsideSlope J R a r top
  have hE := denominator_positive (Γ := Γ) J R a r top
  have hM := outside_norm_positive J R a r top h
  have hD := positive_product E M hE hM
  have prod := qmul_represents z s g (scale E (conjugate g)) E M hE hM
    (displacement_represents J R a r top) (ofGaussian_represents _ M hM)
  have reim : Γ ⊢[PRAAx] equal (mul g (scale E (conjugate g))) (scale (E*M) oneCode) := by
    apply equal_of_values
    · simp only [M, re_mul, re_scale, im_scale, re_conjugate, im_conjugate, re_one]
      ipra_simps
      rw [normSq_eval]
      ring
    · simp only [M, im_mul, re_scale, im_scale, re_conjugate, im_conjugate, im_one]
      ipra_simps
      ring
  exact canonical_unique _ _ _ (E*M) (qmul_canonical _ _) qone_canonical hD
    (represents_congr (.eqRefl _) reim (.eqRefl _) prod) (qone_represents_scaled _)

/-- The exterior factor is exactly its value at the center times the
corresponding affine logarithm factor. -/
theorem outside_factor (J R a r ξ : PTm n) (top : Bool)
    (h : Γ ⊢[PRAAx] lt (clearedRadiusSquare J R a r top) (clearedDistanceSquare J R r top))
    (hξ : Γ ⊢[PRAAx] canonical ξ) :
    let v := displacement J R a r top
    Γ ⊢[PRAAx] qmul v (affine (outsideSlope J R a r top) ξ) ≐ qadd ξ v := by
  let v := displacement J R a r top
  let s := outsideSlope J R a r top
  have done := (qmul_associative v s ξ).eqSymm.eqTrans
    ((qmul_congr (outside_inverse J R a r top h) (.eqRefl _)).eqTrans
      ((qmul_commutative qone ξ).eqTrans
        (qmul_one_right ξ hξ)))
  have left : Γ ⊢[PRAAx] qmul v qone ≐ v := qmul_one_right v (qmul_canonical _ _)
  exact (GaussianRationalCoefficientScaling.qmul_add v qone (qmul s ξ)).eqTrans
    ((qadd_congr left done).eqTrans (GaussianReciprocalHorner.qadd_commutative v ξ))

/-- The reflected affine factor has the same norm as the actual
selected linear factor on the rational unit boundary. -/
theorem inside_factor_norm (J R a r ξ : PTm n) (top : Bool)
    (hc : Γ ⊢[PRAAx] canonical ξ) (hu : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one) :
    Γ ⊢[PRAAx] qnormSq (qadd ξ (displacement J R a r top)) ≐
      qnormSq (affine (insideSlope J R a r top) ξ) := by
  let v := displacement J R a r top
  let s := insideSlope J R a r top
  let a' := qnegative v
  have left : Γ ⊢[PRAAx] qsub ξ a' ≐ qadd ξ v :=
    qadd_congr (.eqRefl _) (GaussianDeterminantSignTransport.negative_involution v (qmul_canonical _ _))
  have product : Γ ⊢[PRAAx] qmul (point a') ξ ≐ qnegative (qmul s ξ) :=
    (qmul_congr (point_negative v) (.eqRefl _)).eqTrans (GaussianInverseBinomialRows.negative_product s ξ).eqSymm
  have right : Γ ⊢[PRAAx] CountedDiskRationalBlaschke.denominator a' ξ ≐ affine s ξ :=
    (qsub_congr (.eqRefl _) product).eqTrans
      (qadd_congr (.eqRefl _) (GaussianDeterminantSignTransport.negative_involution _ (qmul_canonical _ _)))
  exact (GaussianRationalProductWitness.qnormSq_congr left.eqSymm).eqTrans
    ((RetainedHorizontalReflectedCenter.unit_boundary_norm a' ξ (qnegative_canonical v) hc hu).eqTrans
      (GaussianRationalProductWitness.qnormSq_congr right))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskSlopes
