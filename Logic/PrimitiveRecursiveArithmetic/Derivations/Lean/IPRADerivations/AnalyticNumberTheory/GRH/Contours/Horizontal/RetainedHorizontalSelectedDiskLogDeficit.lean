import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskLogTable
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskAffineBoundaryCap

/-! A positive finite boundary logarithm deficit for the actual
selected horizontal disk, with its center value read exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskLogDeficit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qmul qzero)
open GaussianRationalMetric (bounded qsub qnegative subst_qnegative)
open GaussianRationalSyntheticDivision (qone qadd_congr qsub_congr)
open GaussianRationalPolynomialBuffers (added added_length added_evaluation)
open GaussianRationalMonicReduction (constant constant_length constant_evaluation)
open GaussianRationalCoefficientScaling (scaled_length evaluation_linearity)
open RationalGaussianEmbedding (embed embed_canonical)
open RationalGaussianRealPart (real_add)
open RationalArithmetic (add negative multiply multiply_monotone)
open RationalArgmin (rationalLE rationalLE_congr transitive reflexive denominator_positive)
open GaussianRationalSyntheticBounds (add_monotone)
open GaussianPositiveRealArithmetic (sign sign_congr)
open GaussianEuclideanDistanceName (fraction)
open CountedDiskAffineNormMargin (observationClock circularCap fraction_sign fraction_order)
open CountedDiskDyadicLog (scaled logTwo logTwo_upper same_fraction_add)
open CountedDiskAffineLogHarnack (logPrecision logDegree logStage)
open CountedDiskMercatorLogFold (factorPrecision)
open RetainedHorizontalSelectedDiskLogTable
  (slopes commonDenominator common_denominator_two slopes_bounded logPolynomial log_polynomial_length
    log_polynomial_center affineProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def logBuffer (J R B : PTm n) (top : Bool) : PTm n :=
  let k := observationClock B
  logPolynomial J R (factorPrecision (length R) (logPrecision (length R) k)) top

def degree (J R B : PTm n) (top : Bool) : PTm n :=
  logDegree (length R) (commonDenominator J R top) (observationClock B)

def charge (J R B : PTm n) (top : Bool) : PTm n :=
  circularCap (logStage (length R) (commonDenominator J R top) (observationClock B)) B

def deficit (J R B : PTm n) (top : Bool) : PTm n :=
  let d := degree J R B top
  added (constant (embed (charge J R B top)) (succ d))
    (GaussianRationalCoefficientScaling.scaled (logBuffer J R B top) (qnegative qone)) (succ d)

theorem deficit_length (J R B : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] length (deficit J R B top) ≐ succ (degree J R B top) :=
  added_length _ _ _

theorem deficit_evaluation (J R B ξ : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] evaluate (deficit J R B top) ξ ≐
      qsub (embed (charge J R B top)) (evaluate (logBuffer J R B top) ξ) := by
  let d := degree J R B top
  let C := embed (charge J R B top)
  let P := logBuffer J R B top
  let x := evaluate P ξ
  let M : PTm n := qnegative qone
  have hP : Γ ⊢[PRAAx] length P ≐ succ d := log_polynomial_length J R _ top
  have cv : Γ ⊢[PRAAx] evaluate (constant C (succ d)) ξ ≐ C :=
    (constant_evaluation C (succ d) ξ).eqTrans (GaussianTranslatedNonconstant.recode_eq _ (embed_canonical _))
  have neg : Γ ⊢[PRAAx] qmul M x ≐ qnegative x := by
    have xC : Γ ⊢[PRAAx] GaussianRationalHorner.canonical x :=
      GaussianRationalHorner.horner_canonical _ _ _
    have h := (GaussianRationalPowerAlgebra.qmul_commutative qone x).eqTrans
      (GaussianReciprocalHorner.qmul_one_right x xC)
    have e : Γ ⊢[PRAAx] qnegative (qmul qone x) ≐ qnegative x := by
      ipra_congr (qnegative (var 0) : PTm 1) with [h]
    exact (GaussianInverseBinomialRows.negative_product qone x).eqSymm.eqTrans e
  exact (added_evaluation _ _ _ ξ (constant_length C (succ d) (Common.one_le_succ d))
    ((scaled_length P M).eqTrans hP)).eqTrans
    (qadd_congr cv ((evaluation_linearity P M ξ).eqTrans neg))

/-- The exact center value is the chosen log cap, since each
normalized affine logarithm vanishes at the center. -/
theorem deficit_center (J R B : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] evaluate (deficit J R B top) qzero ≐ embed (charge J R B top) :=
  (deficit_evaluation J R B qzero top).eqTrans
    ((qsub_congr (.eqRefl _) (log_polynomial_center J R _ top)).eqTrans
      (GaussianRationalReconstruction.qsub_zero_right _ (embed_canonical _)))

private theorem charge_recode (J R B : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] RationalArithmetic.recode (charge J R B top) ≐ charge J R B top := by
  let C := charge J R B top
  have hC : Γ ⊢[PRAAx] RationalNormalForm.wellFormed C := RationalArithmetic.add_guard _ _
  exact RationalFiniteSum.canonical_equal _ _ _ _ _ _ (RationalArithmetic.recode_guard _)
    hC (RationalArithmetic.recode_value C) (RationalRepresentations.represents_self C)
    (denominator_positive C) (denominator_positive C) (by apply ZT.derive; rfl)

/-- An actual affine product norm cap certifies nonnegative real
deficit for the original finite boundary polynomial. -/
theorem deficit_nonnegative (J R B ξ : PTm n) (top : Bool)
    (hξ : Γ ⊢[PRAAx] bounded ξ one one)
    (hcap : Γ ⊢[PRAAx] bounded (affineProduct J R ξ top) (pw two B) one) :
    Γ ⊢[PRAAx] sign (fstT (evaluate (deficit J R B top) ξ)) := by
  let C := charge J R B top
  let x := evaluate (logBuffer J R B top) ξ
  have cap : Γ ⊢[PRAAx] rationalLE (fstT x) C :=
    CountedDiskAffineBoundaryCap.pointwise_polynomial_cap
      (slopes J R top) (length R) (commonDenominator J R top) B ξ
      (common_denominator_two J R top) (slopes_bounded J R top) hξ hcap
  have real : Γ ⊢[PRAAx] fstT (evaluate (deficit J R B top) ξ) ≐ add C (negative (fstT x)) :=
    (congrFst (deficit_evaluation J R B ξ top)).eqTrans
      ((real_add (embed C) (qnegative x)).eqTrans
        (RationalAlgebra.add_congr ((fst_pair _ _).eqTrans (charge_recode J R B top)) (fst_pair _ _)))
  exact sign_congr real.eqSymm (CountedDiskPoissonComparison.deficit_nonnegative _ _ cap)

/-- The center cap is at most one plus the dyadic norm exponent. -/
theorem charge_upper (J R B : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] rationalLE (charge J R B top) (fraction (succ B) one) := by
  let p := logStage (length R) (commonDenominator J R top) (observationClock B)
  have h64 : Γ ⊢[PRAAx] le one (num 64 : PTm n) := Common.one_le_succ (num 63)
  have main : Γ ⊢[PRAAx] rationalLE (CountedDiskDyadicLog.scaled B (logTwo p)) (fraction B one) :=
    rationalLE_congr (.eqRefl _) (RationalSumConstants.multiply_one_right _ (RationalNormalForm.normalize_well_formed _ _ (le_refl one)))
      (multiply_monotone (fraction B one) _ _ (fraction_sign _ _ (le_refl one)) (logTwo_upper p))
  have small : Γ ⊢[PRAAx] rationalLE (fraction one (num 64)) (fraction one one) :=
    fraction_order _ _ _ _ h64 (le_refl one)
      (le_congr (one_mul one).eqSymm (one_mul _).eqSymm h64)
  exact rationalLE_congr (.eqRefl _)
    ((same_fraction_add B one one (le_refl one)).eqTrans
      (RationalNonnegativePowers.fraction_congr (succ_eq_add_one B).eqSymm (.eqRefl _)))
    (add_monotone _ _ _ _ main small)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskLogDeficit
