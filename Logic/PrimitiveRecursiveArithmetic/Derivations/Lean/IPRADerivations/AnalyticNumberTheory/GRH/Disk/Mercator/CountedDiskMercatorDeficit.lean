import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskAffineBoundaryCap

/-! The positive finite log-deficit polynomial for a supplied finite
strict affine slope table. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorDeficit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qmul qzero)
open GaussianRationalMetric (bounded qsub qnegative)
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
open CountedDiskAffineNormMargin (observationClock subst_observationClock circularCap subst_circularCap fraction_sign fraction_order)
open CountedDiskDyadicLog (scaled logTwo logTwo_upper same_fraction_add)
open CountedDiskAffineLogHarnack (logDegree subst_logDegree logStage subst_logStage)
open CountedDiskMercatorSum (polynomial polynomial_evaluation slopesBounded subst_polynomial)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def degree (N D B : PTm n) : PTm n := logDegree N D (observationClock B)

def logBuffer (S N D B : PTm n) : PTm n := polynomial S N (degree N D B)

def charge (N D B : PTm n) : PTm n := circularCap (logStage N D (observationClock B)) B

def deficit (S N D B : PTm n) : PTm n :=
  let d := degree N D B
  added (constant (embed (charge N D B)) (succ d))
    (GaussianRationalCoefficientScaling.scaled (logBuffer S N D B) (qnegative qone)) (succ d)

ipra_subst degree [subst_logDegree,subst_observationClock]
ipra_subst logBuffer [subst_polynomial]
ipra_subst charge [subst_circularCap,subst_logStage,subst_observationClock]
ipra_subst deficit [GaussianRationalPolynomialBuffers.subst_added,
  GaussianRationalMonicReduction.subst_constant,RationalGaussianEmbedding.subst_embed,
  GaussianRationalCoefficientScaling.subst_scaled,GaussianRationalSyntheticDivision.subst_qone]

theorem deficit_length (S N D B : PTm n) :
    Γ ⊢[PRAAx] length (deficit S N D B) ≐ succ (degree N D B) :=
  added_length _ _ _

theorem deficit_evaluation (S N D B ξ : PTm n) :
    Γ ⊢[PRAAx] evaluate (deficit S N D B) ξ ≐
      qsub (embed (charge N D B)) (evaluate (logBuffer S N D B) ξ) := by
  let d := degree N D B
  let C := embed (charge N D B)
  let P := logBuffer S N D B
  let x := evaluate P ξ
  let M : PTm n := qnegative qone
  have hP : Γ ⊢[PRAAx] length P ≐ succ d := (polynomial_evaluation S N d ξ).andE₁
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
theorem deficit_center (S N D B : PTm n) :
    Γ ⊢[PRAAx] evaluate (deficit S N D B) qzero ≐ embed (charge N D B) :=
  (deficit_evaluation S N D B qzero).eqTrans
    ((qsub_congr (.eqRefl _) ((polynomial_evaluation S N (degree N D B) qzero).andE₂.eqTrans
      (CountedDiskMercatorCenter.factor_sum_at_center S N _))).eqTrans
      (GaussianRationalReconstruction.qsub_zero_right _ (embed_canonical _)))

private theorem charge_recode (N D B : PTm n) :
    Γ ⊢[PRAAx] RationalArithmetic.recode (charge N D B) ≐ charge N D B := by
  let C := charge N D B
  have hC : Γ ⊢[PRAAx] RationalNormalForm.wellFormed C := RationalArithmetic.add_guard _ _
  exact RationalFiniteSum.canonical_equal _ _ _ _ _ _ (RationalArithmetic.recode_guard _)
    hC (RationalArithmetic.recode_value C) (RationalRepresentations.represents_self C)
    (denominator_positive C) (denominator_positive C) (by apply ZT.derive; rfl)

/-- An actual affine product norm cap certifies nonnegative real
deficit for the original finite boundary polynomial. -/
theorem deficit_nonnegative (S N D B ξ : PTm n)
    (hD : Γ ⊢[PRAAx] le two D) (hS : Γ ⊢[PRAAx] slopesBounded S N D)
    (hξ : Γ ⊢[PRAAx] bounded ξ one one)
    (hcap : Γ ⊢[PRAAx] bounded (CountedDiskAffineLogFold.product S N ξ) (pw two B) one) :
    Γ ⊢[PRAAx] sign (fstT (evaluate (deficit S N D B) ξ)) := by
  let C := charge N D B
  let x := evaluate (logBuffer S N D B) ξ
  have cap : Γ ⊢[PRAAx] rationalLE (fstT x) C :=
    CountedDiskAffineBoundaryCap.pointwise_polynomial_cap
      S N D B ξ hD hS hξ hcap
  have real : Γ ⊢[PRAAx] fstT (evaluate (deficit S N D B) ξ) ≐ add C (negative (fstT x)) :=
    (congrFst (deficit_evaluation S N D B ξ)).eqTrans
      ((real_add (embed C) (qnegative x)).eqTrans
        (RationalAlgebra.add_congr ((fst_pair _ _).eqTrans (charge_recode N D B)) (fst_pair _ _)))
  exact sign_congr real.eqSymm (CountedDiskPoissonComparison.deficit_nonnegative _ _ cap)

/-- The center cap is at most one plus the dyadic norm exponent. -/
theorem charge_upper (N D B : PTm n) :
    Γ ⊢[PRAAx] rationalLE (charge N D B) (fraction (succ B) one) := by
  let p := logStage N D (observationClock B)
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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorDeficit
