import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorRadialBudget
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GaussianCompactLogarithmBounds
import IPRADerivations.Analysis.Optimization.Convexity.Secants.RationalMultiplicativeConvexity

/-! # Center normalization for the literal affine factor logarithm -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorFactorLog

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (canonical qadd qzero hornerF horner_succ)
open GaussianRationalSyntheticDivision (qone qzero_canonical qzero_add qsub_congr qmul_zero_right)
open GaussianRationalMetric (bounded distanceBounded qsub qnormSq qnormSq_represents)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open CountedDiskMercatorLogStep (normNum normDen norm_den_positive)
open CountedDiskMercatorCell (degree)
open CountedDiskMercatorLogCell (realTwice real_twice_sub)
open CountedDiskMercatorRadialTelescope (logSample)
open CountedDiskMercatorRadialBudget (meshCount mesh_positive observationStage paid_original_endpoint)
open GaussianPositiveRationalLogarithm (sample)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFiniteLogarithmPolynomial (value polynomial polynomial_evaluation polynomial_length polynomial_constant)
open ComplexLogarithmRemainder (normSq oneCode normSq_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem norm_one_ratio : Γ ⊢[PRAAx] normNum (qone : PTm n) ≐ normDen qone := by
  let a : PTm n := qone
  have raw := qnormSq_represents (Γ := Γ) a (rawGaussian a) (rawDen a) (raw_den_positive a) (raw_represents a)
  have known := qnormSq_represents (Γ := Γ) a oneCode one (le_refl _) (GaussianRationalHorner.ofGaussian_represents _ _ (le_refl _))
  have e : Γ ⊢[PRAAx] normNum a*(one*one) ≐ normSq oneCode*normDen a :=
    RationalMultiplicativeConvexity.natural_representation_cross _ _ _ _ _ raw known
  exact ((congrMul (.eqRefl (normNum a)) (one_mul one)).eqTrans (Common.mul_one_right _)).eqSymm.eqTrans
    (e.eqTrans ((congrMul normSq_one (.eqRefl _)).eqTrans (one_mul _)))

theorem center_sample_error (p : PTm n) : Γ ⊢[PRAAx]
    distanceBounded (logSample p qone) qzero (num 25) (unit p) := by
  let a : PTm n := normNum qone
  let b : PTm n := normDen qone
  have hb := norm_den_positive (Γ := Γ) (qone : PTm n)
  have ha := le_congr (.eqRefl _) (norm_one_ratio (Γ := Γ)).eqSymm hb
  have eq : Γ ⊢[PRAAx] a*one ≐ b*one := congrMul norm_one_ratio (.eqRefl _)
  have first := GaussianPositiveRationalLogarithmProperness.equal_ratio_diagonal p a b one one
    (.andI ha hb) (.andI (le_refl _) (le_refl _)) eq
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p) first (GaussianCompactLogarithmBounds.sample_one_bound p))

theorem mercator_zero (d : PTm n) : Γ ⊢[PRAAx] value d qzero ≐ qzero := by
  let C := polynomial d
  exact (polynomial_evaluation d qzero).eqSymm.eqTrans
    ((congrAp3 hornerF (polynomial_length d) (.eqRefl _) (.eqRefl _)).eqTrans
      ((horner_succ C qzero d).eqTrans
        ((GaussianRationalSyntheticDivision.qadd_congr (qmul_zero_right _) (polynomial_constant d)).eqTrans
          (qzero_add _ qzero_canonical))))

private theorem doubled_real_zero : Γ ⊢[PRAAx] realTwice (qzero : PTm n) ≐ qzero := by
  have h1 : Γ ⊢[PRAAx] qsub (qzero : PTm n) qzero ≐ qzero := GaussianCoefficientNormOrder.qsub_self _
  have h2 : Γ ⊢[PRAAx] realTwice (qsub (qzero : PTm n) qzero) ≐ realTwice qzero := by
    ipra_congr (realTwice (var 0) : PTm 1) with [h1]
  exact h2.eqSymm.eqTrans ((real_twice_sub qzero qzero qzero_canonical).eqTrans (GaussianCoefficientNormOrder.qsub_self _))

private theorem center_paid (D k : PTm n) : Γ ⊢[PRAAx]
    distanceBounded (logSample (observationStage D k) qone) qzero one (unit k) := by
  let X := num 6*meshCount D k
  let p := observationStage D k
  have hX : Γ ⊢[PRAAx] le (num 6) X :=
    le_congr (Common.mul_one_right _ ) (.eqRefl _) (mul_le_mul_left (num 6) (mesh_positive D k))
  have more : Γ ⊢[PRAAx] le (num 25) (unit X) :=
    le_trans (by
      exact le_congr (.eqRefl _) (pw_numeral 2 6).eqSymm (by ipra_le 39))
      (pw_le_pw_exp (Common.one_le_succ one) hX)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive p) (unit_positive k)
    (le_congr (.eqRefl _) ((pw_add two k X).eqSymm.eqTrans (one_mul _).eqSymm)
      (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left (unit k) more)))
    (center_sample_error p)

/-- The literal original scalar log of an affine factor's squared norm is
within the stated dyadic error of twice the real finite Mercator sample. -/
theorem original_affine_log (w D k : PTm n) (hD : Γ ⊢[PRAAx] le two D)
    (hw : Γ ⊢[PRAAx] canonical w) (hb : Γ ⊢[PRAAx] bounded w (pred D) D) :
    Γ ⊢[PRAAx] distanceBounded (logSample (observationStage D k) (qadd qone w))
      (realTwice (value (degree D k) w)) (num 5) (unit k) := by
  let d := degree D k
  let p := observationStage D k
  let x := logSample p (qadd qone w)
  let z := logSample p qone
  let y := realTwice (value d w)
  have ez : Γ ⊢[PRAAx] realTwice (value d qzero) ≐ qzero := by
    have h : Γ ⊢[PRAAx] realTwice (value d qzero) ≐ realTwice qzero := by
      ipra_congr (realTwice (var 0) : PTm 1) with [mercator_zero d]
    exact h.eqTrans doubled_real_zero
  have residual : Γ ⊢[PRAAx] distanceBounded (qsub x z) y (num 4) (unit k) :=
    distance_congr (.eqRefl _) ((qsub_congr (.eqRefl _) ez).eqTrans
      (GaussianRationalReconstruction.qsub_zero_right _ (GaussianRationalHorner.qmul_canonical _ _)))
      (.eqRefl _) (.eqRefl _) (paid_original_endpoint w D k hD hw hb)
  have first : Γ ⊢[PRAAx] distanceBounded x (qsub x z) one (unit k) := by
    have hx : Γ ⊢[PRAAx] canonical x := GaussianPositiveRationalLogarithm.sample_canonical _ _ _
    have hz : Γ ⊢[PRAAx] canonical z := GaussianPositiveRationalLogarithm.sample_canonical _ _ _
    have sum : Γ ⊢[PRAAx] qadd (qsub x z) z ≐ x :=
      (GaussianReciprocalHorner.qadd_commutative _ _).eqTrans (GaussianRationalLinearProduct.add_sub_right z x hx)
    have e : Γ ⊢[PRAAx] qsub x (qsub x z) ≐ z :=
      (qsub_congr sum.eqSymm (.eqRefl _)).eqTrans (GaussianRationalSyntheticDivision.qadd_sub_cancel _ z hz)
    exact bound_congr e.eqSymm (.eqRefl _) (.eqRefl _)
      ((GaussianReconstructionRoots.distance_zero_iff z one (unit k) (unit_positive k)).iffMp (center_paid D k))
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive k) first residual)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorFactorLog
