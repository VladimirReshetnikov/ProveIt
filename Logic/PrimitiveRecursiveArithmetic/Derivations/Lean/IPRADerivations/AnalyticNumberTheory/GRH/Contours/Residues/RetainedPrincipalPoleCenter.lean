import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.PrincipalPoleContourGuards
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorKernelCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourAppendPoint
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterIntegralAnchor
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeightRational
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator
import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalTravelScaling

/-! The actual selected principal pole contributes the smoothed main term at Re = 1. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalPoleCenter

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ComplexLogarithmRemainder (code zeroCode oneCode scale eval_re_code eval_im_code)
open GaussianRootAlgebra (equal equal_of_values equal_refl re_zero im_zero re_neg im_neg)
open GaussianRationalHorner (qmul qzero ofGaussian ofGaussian_canonical ofGaussian_represents
  canonical_unique represents_congr zero_represents positive_product)
open GaussianRationalMetric (qsub distanceBounded)
open GaussianRationalSyntheticDivision (qone qzero_canonical qmul_congr qsub_congr qmul_zero_right)
open GaussianRationalNaturalScale (natScale natScale_as_product naturalPoint)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_congr radius_multiply radius_bounded)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianRationalReciprocal (reciprocal)
open RetainedHorizontalContourGeometry (point kernelDenominator)
open RetainedHorizontalContourKernel (powerSample kernel)
open RetainedRightContourKernelError (phaseBudget)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RetainedInteriorKernelCoordinates (rootAbscissa root_kernel_at)
open GaussianRationalL1 (rawDen raw_den_positive)
open RetainedRectangleRootSelection (crossingBit)
open RetainedRectangleResidueSampling (rootKernel residueRow residue_row_selected)
open RetainedContourAppendPoint (appendPoint append_point_last)
open PrincipalPoleContourGuards (pole pole_raw_real pole_raw_imag)
open ComplexQuarticVariation (weight weightedPhase)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact principal pole contribution before the winding factor. -/
def center (y h : PTm n) : PTm n := radiusPoint (two*y+h) two

private theorem sample_at_zero_ordinate (p N a b S : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hab : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] ComplexPhase.sample p N a b S ≐ qone := by
  have coeff : Γ ⊢[PRAAx] ComplexPhase.coefficient a b S ≐ qzero := by
    have value : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.neg (ComplexPhase.numerator a b)) zeroCode := by
      apply equal_of_values
      · simp only [re_neg,ComplexPhase.numerator,eval_re_code,re_zero,ZT.toZ_ofNat]
        ipra_simps
        ring
      · rw [im_neg,ComplexPhase.numerator,eval_im_code,im_zero]
        simp only [ZT.toZ]
        linear_combination -(natEq hab)
    exact canonical_unique _ _ _ S (GaussianRationalMetric.qnegative_canonical _) qzero_canonical hS
      (represents_congr (.eqRefl _) value (.eqRefl _) (ComplexPhase.coefficient_represents a b S hS))
      (zero_represents S)
  let I := GaussianRadiusExponentialName.index (ComplexPhase.radius N a b S) p
  let u := GaussianRadiusExponentialName.inputPrecision (ComplexPhase.radius N a b S) p
  let H := ComplexPhase.logSample (ComplexPhase.logClock u N a b S) N
  have z : Γ ⊢[PRAAx] GaussianFastValueCut.recode (qmul H (ComplexPhase.coefficient a b S)) ≐ qzero :=
    (GaussianNameArithmetic.recode_congr ((qmul_congr (.eqRefl _) coeff).eqTrans (qmul_zero_right H))).eqTrans
      (canonical_unique _ _ _ _ (GaussianFastValueCut.recode_canonical _) qzero_canonical
        (raw_den_positive qzero) (GaussianFastValueCut.recode_represents qzero)
        (GaussianRationalL1.raw_represents qzero))
  exact (ComplexPhase.sample_finite p N a b S).eqTrans
    ((GaussianRationalFiniteSum.sum_index_congr GaussianRationalPolynomialExponential.scalarBody
      (.eqRefl (succ I)) z).eqTrans (GaussianGammaCanonicalTailExponential.scalar_zero_point I))

private theorem natural_as_radius (N : PTm n) : Γ ⊢[PRAAx] naturalPoint N ≐ radiusPoint N one := by
  apply canonical_unique _ _ _ one (ofGaussian_canonical _ _ (le_refl one))
    (ofGaussian_canonical _ _ (le_refl one)) (le_refl one)
    (hrv := GaussianDominantPairAlgebra.radius_represents N one (le_refl one))
  apply represents_congr (.eqRefl _) ?_ (.eqRefl _) (GaussianRationalNaturalScale.natural_point_represents N)
  apply equal_of_values
  · rw [GaussianRootAlgebra.re_scale,GaussianRootAlgebra.re_one]
    simp only [radiusNumerator,eval_re_code,ZT.toZ_ofNat]
    ring
  · rw [GaussianRootAlgebra.im_scale,GaussianRootAlgebra.im_one]
    simp only [radiusNumerator,eval_im_code,ZT.toZ_ofNat,Q.mk_zero,map_zero]
    ring

private theorem inverse_power_one (N : PTm n) :
    Γ ⊢[PRAAx] RawCharacterIntegralAnchor.inversePower one N ≐ radiusPoint one N := by
  unfold RawCharacterIntegralAnchor.inversePower
  ipra_congr (ofGaussian oneCode (var 0) : PTm 1) with [pw_one N]
    using [ComplexLogarithmRemainder.oneCode,radiusPoint,radiusNumerator]

private theorem exact_square_product (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] qmul (naturalPoint (pw N (num 3))) (RawCharacterIntegralAnchor.inversePower one N) ≐
      radiusPoint (N*N) one := by
  have cube : Γ ⊢[PRAAx] pw N (num 3) ≐ (N*N)*N :=
    (pw_succ N two).eqTrans (congrMul ((pw_succ N one).eqTrans (congrMul (pw_one N) (.eqRefl N))) (.eqRefl N))
  have product := radius_multiply (Γ := Γ) (pw N (num 3)) one one N (le_refl one) hN
  exact (qmul_congr (natural_as_radius _) (inverse_power_one N)).eqTrans
    (product.eqTrans ((radius_congr ((Common.mul_one_right _).eqTrans cube) (one_mul _)).eqTrans
      ((radius_congr (.eqRefl _) (one_mul N).eqSymm).eqTrans
        (radius_rescale _ _ N (le_refl one) hN))))

/-- At an exactly real abscissa one, even the original rounded power uses the integral root sample. -/
theorem real_one_power (p N S a b : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S) (hab : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] distanceBounded (powerSample p N S S a b) (radiusPoint (N*N) one)
      (pw N (num 3)) (unit p) := by
  let W := weight p one one N
  let C := pw N (num 3)
  have normalized : Γ ⊢[PRAAx] weight p (monus (two*S) S) S N ≐ W := by
    have exponent : Γ ⊢[PRAAx] monus (two*S) S ≐ S := Common.monus_of_eq (by ipra_ring)
    have cross : Γ ⊢[PRAAx] monus (two*S) S*one ≐ one*S :=
      (Common.mul_one_right _).eqTrans (exponent.eqTrans (one_mul S).eqSymm)
    have e := rw_equivalent_exponents p N hS (le_refl one) cross
    change Γ ⊢[PRAAx] ofGaussian (scale (rootWeight p (monus (two*S) S) S N) oneCode) (unit p) ≐
      ofGaussian (scale (rootWeight p one one N) oneCode) (unit p)
    ipra_congr (ofGaussian (scale (var 0) oneCode) (var 1) : PTm 2)
      with [e,.eqRefl (unit p)] using [ComplexLogarithmRemainder.scale,ComplexLogarithmRemainder.oneCode]
  have w : Γ ⊢[PRAAx] weightedPhase p p (monus (two*S) S) S b a S N ≐ W :=
    (qmul_congr normalized (sample_at_zero_ordinate p N b a S hS hab.eqSymm)).eqTrans
      (GaussianReciprocalHorner.qmul_one_right W (ofGaussian_canonical _ _ (unit_positive p)))
  exact distance_congr
    ((GaussianRationalNaturalScale.natScale_congr (.eqRefl C) w).eqTrans (natScale_as_product C W)).eqSymm
    (exact_square_product N hN) (Common.mul_one_right C) (.eqRefl _)
    (GaussianRationalRoundedPower.distance_mul_left_one (unit_positive p)
      (GaussianNamedNaturalScale.natural_point_bound C) (RawCharacterIntegralAnchor.integral_weight_distance p one N hN))

private theorem real_point (N S a b : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hab : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] point (N*S) S a b ≐ radiusPoint N one := by
  have raw : Γ ⊢[PRAAx] point (N*S) S a b ≐ radiusPoint (N*S) S := by
    apply canonical_unique _ _ _ S (ofGaussian_canonical _ _ hS) (ofGaussian_canonical _ _ hS) hS
      (hrv := GaussianDominantPairAlgebra.radius_represents _ _ hS)
    apply represents_congr (.eqRefl _) ?_ (.eqRefl _) (ofGaussian_represents _ _ hS)
    apply equal_of_values
    · simp only [radiusNumerator,eval_re_code]
    · rw [radiusNumerator,eval_im_code,eval_im_code]
      rw [ZT.toZ_ofNat]
      simp only [ZT.toZ,Q.mk_zero,map_zero]
      linear_combination (natEq hab)
  exact raw.eqTrans ((radius_congr (.eqRefl _) (one_mul S).eqSymm).eqTrans
    (radius_rescale N one S (le_refl one) hS))

private theorem reciprocal_at_one (h S a b : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hab : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] reciprocal (kernelDenominator h S S a b) ≐ radiusPoint one (two*h) := by
  let D := kernelDenominator h S S a b
  let Q := radiusPoint one (two*h)
  have htwo : Γ ⊢[PRAAx] le one two := Common.one_le_succ one
  have hd := positive_product (Γ := Γ) two h htwo hh
  have p₁ : Γ ⊢[PRAAx] point S S a b ≐ radiusPoint one one := by
    have e : Γ ⊢[PRAAx] point S S a b ≐ point (one*S) S a b := by
      ipra_congr (point (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [(one_mul S).eqSymm,.eqRefl S,.eqRefl a,.eqRefl b] using [RetainedHorizontalContourGeometry.subst_point]
    exact e.eqTrans (real_point one S a b hS hab)
  have p₂ : Γ ⊢[PRAAx] point (S+S) S a b ≐ radiusPoint two one := by
    have e : Γ ⊢[PRAAx] point (S+S) S a b ≐ point (two*S) S a b := by
      ipra_congr (point (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [(by ipra_ring),.eqRefl S,.eqRefl a,.eqRefl b] using [RetainedHorizontalContourGeometry.subst_point]
    exact e.eqTrans (real_point two S a b hS hab)
  have read : Γ ⊢[PRAAx] D ≐ radiusPoint (two*h) one := by
    exact (qmul_congr (qmul_congr (.eqRefl (radiusPoint h one)) p₁) p₂).eqTrans
      ((qmul_congr (radius_multiply h one one one (le_refl one) (le_refl one)) (.eqRefl _)).eqTrans
        ((qmul_congr (radius_congr (Common.mul_one_right h) (one_mul one)) (.eqRefl _)).eqTrans
          ((radius_multiply h one two one (le_refl one) (le_refl one)).eqTrans
            (radius_congr (mul_comm h two) (one_mul one)))))
  have inverse : Γ ⊢[PRAAx] qmul Q D ≐ qone :=
    (qmul_congr (.eqRefl _) read).eqTrans
      (GaussianRationalTravelScaling.inverse_radius (two*h) one hd (le_refl one))
  have lo : Γ ⊢[PRAAx] le S (num 4*S) := le_of_eq_add (d := num 3*S) (by ipra_ring)
  have hit := GaussianRationalLowerBounds.reciprocal_identity_of_lower D one (num 4) (le_refl one)
    (Common.one_le_succ (num 3)) (RetainedRealKernelPrecision.kernel_denominator_real_lower h S S a b hh hS lo)
  exact (GaussianReciprocalHorner.qmul_one_right _ (GaussianRationalReciprocal.reciprocal_canonical D)).eqSymm.eqTrans
    ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
      ((qmul_congr inverse.eqSymm (.eqRefl _)).eqTrans
        ((GaussianReciprocalHorner.qmul_associative Q D (reciprocal D)).eqTrans
          ((qmul_congr (.eqRefl _) hit).eqTrans
            (GaussianReciprocalHorner.qmul_one_right Q (ofGaussian_canonical _ _ hd))))))

private theorem centered_square_difference (y h : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] qmul (radiusPoint one (two*h))
      (qsub (radiusPoint ((y+h)*(y+h)) one) (radiusPoint (y*y) one)) ≐ center y h := by
  let T := (two*y+h)*h
  let P := radiusPoint (y*y) one
  let Q := radiusPoint T one
  have read : Γ ⊢[PRAAx] GaussianRationalHorner.qadd P Q ≐ radiusPoint ((y+h)*(y+h)) one :=
    (GaussianEulerIncompleteFactorialDenominator.radius_add_same (y*y) T one (le_refl one)).eqTrans
      (radius_congr (by dsimp only [T]; ipra_ring) (.eqRefl _))
  have diff : Γ ⊢[PRAAx] qsub (radiusPoint ((y+h)*(y+h)) one) P ≐ Q :=
    (qsub_congr read.eqSymm (.eqRefl _)).eqTrans
      (GaussianRationalSyntheticDivision.qadd_sub_cancel P Q (ofGaussian_canonical _ _ (le_refl one)))
  have htwo : Γ ⊢[PRAAx] le one two := Common.one_le_succ one
  exact (qmul_congr (.eqRefl _) diff).eqTrans
    ((radius_multiply one (two*h) T one (positive_product _ _ htwo hh) (le_refl one)).eqTrans
      ((radius_congr (one_mul T) (Common.mul_one_right (two*h))).eqTrans
        (radius_rescale (two*y+h) two h htwo hh)))

/-- The literal kernel sample at the principal pole approximates `y+h/2`,
with the original power clock and denominator `2*h`. -/
theorem root_kernel_against_center (p y h J : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] distanceBounded (rootKernel p y h J (pole J)) (center y h)
      (phaseBudget y h) ((two*h)*unit p) := by
  let P := pole J
  let S := rawDen P
  let a := imagPositive P
  let b := imagNegative P
  let V := qsub (powerSample p (y+h) S S a b) (powerSample p y S S a b)
  let W := qsub (radiusPoint ((y+h)*(y+h)) one) (radiusPoint (y*y) one)
  let R := radiusPoint one (two*h)
  have hS := raw_den_positive (Γ := Γ) P
  have hab := pole_raw_imag (Γ := Γ) J
  have abscissa : Γ ⊢[PRAAx] rootAbscissa J P ≐ S :=
    Common.monus_of_eq ((pole_raw_real J).eqTrans (add_comm _ _))
  have read : Γ ⊢[PRAAx] rootKernel p y h J P ≐ kernel p y h S S a b := by
    refine (root_kernel_at p y h J P).eqTrans ?_
    ipra_congr (kernel (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
      with [.eqRefl p,.eqRefl y,.eqRefl h,abscissa,.eqRefl S,.eqRefl a,.eqRefl b]
      using [RetainedHorizontalContourKernel.subst_kernel]
  have earlier := GaussianNamedDifference.difference_distance _ _ _ _ _ _ _ (unit_positive p)
    (real_one_power p (y+h) S a b (le_trans hy (le_add_right y h)) hS hab)
    (real_one_power p y S a b hy hS hab)
  have hD : Γ ⊢[PRAAx] le one (two*h) := positive_product _ _ (Common.one_le_succ one) hh
  have equal : Γ ⊢[PRAAx] rootKernel p y h J P ≐ qmul R V :=
    read.eqTrans ((qmul_congr (.eqRefl _) (reciprocal_at_one h S a b hh hS hab)).eqTrans
      (GaussianRationalPowerAlgebra.qmul_commutative V R))
  exact distance_congr equal.eqSymm (centered_square_difference y h hh) (one_mul _) (.eqRefl _)
    (GaussianRationalRoundedPower.distance_mul_left hD (unit_positive p) (radius_bounded one _ hD) earlier)

/-- The actual appended and selected residue has the same main-term estimate.
The crossing premise is produced by `computed_principal_pole_residual`. -/
theorem appended_pole_against_center (p y h J S X U R : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hit : Γ ⊢[PRAAx] crossingBit J S X U (entry (appendPoint R (pole J)) (length R)) ≐ one) :
    Γ ⊢[PRAAx] distanceBounded
      (residueRow p y h J S X U (entry (appendPoint R (pole J)) (length R))) (center y h)
      (phaseBudget y h) ((two*h)*unit p) := by
  let r := entry (appendPoint R (pole J)) (length R)
  have e : Γ ⊢[PRAAx] rootKernel p y h J r ≐ rootKernel p y h J (pole J) := by
    ipra_congr (rootKernel (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl p,.eqRefl y,.eqRefl h,.eqRefl J,append_point_last R (pole J)]
      using [RetainedRectangleResidueSampling.subst_rootKernel]
  exact distance_congr ((residue_row_selected p y h J S X U r hit).eqTrans e).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (root_kernel_against_center p y h J hy hh)

/-- At the two cutoffs the main terms add exactly when the smoothing width doubles. -/
theorem center_at_double (y h : PTm n) :
    Γ ⊢[PRAAx] center (two*y) (two*h) ≐ GaussianRationalHorner.qadd (center y h) (center y h) :=
  (radius_congr (show Γ ⊢[PRAAx] two*(two*y)+two*h ≐ (two*y+h)+(two*y+h) by ipra_ring)
    (.eqRefl two)).eqTrans
      (GaussianEulerIncompleteFactorialDenominator.radius_add_same (two*y+h) (two*y+h) two
        (Common.one_le_succ one)).eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalPoleCenter
