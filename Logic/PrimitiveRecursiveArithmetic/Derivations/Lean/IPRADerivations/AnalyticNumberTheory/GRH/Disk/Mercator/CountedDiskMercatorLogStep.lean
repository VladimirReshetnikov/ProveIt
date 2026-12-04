import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorRadialStep
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Increments.GaussianPositiveRationalLogarithmSignedIncrement
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalNormSquareTransport
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianIntegerFractionPowers

/-! # The original scalar logarithm increment for a Gaussian radial step -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorLogStep

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul canonical positive_product ofGaussian_canonical ofGaussian_represents canonical_unique)
open GaussianRationalMetric (qsub bounded distanceBounded qnormSq qnormSq_represents)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr qsub_congr qadd_sub_cancel qadd_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalLowerBounds (lower norm_positive lower_to_cleared)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open ComplexLogarithmRemainder (normSq oneCode scale eval_re_code eval_im_code)
open GaussianPositiveRationalLogarithm (fraction source)
open GaussianPositiveRationalLogarithmSignedIncrement (linear observed budget denominator)
open GaussianEuclideanDistanceName renaming fraction → scalarFraction
open RationalGaussianEmbedding (embed embed_canonical embed_from_representation)
open RationalGaussianRealPart (embed_congr)
open RationalArithmetic (add multiply)
open CountedDiskMercatorRadialStep (relativeStep relative_norm_square near_one_norm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def normNum (q : PTm n) : PTm n := normSq (rawGaussian q)
def normDen (q : PTm n) : PTm n := rawDen q*rawDen q

def correction (q h : PTm n) : PTm n :=
  add (multiply (scalarFraction two one) (fstT (relativeStep q h))) (qnormSq (relativeStep q h))

theorem norm_den_positive (q : PTm n) : Γ ⊢[PRAAx] le one (normDen q) :=
  positive_product _ _ (raw_den_positive q) (raw_den_positive q)

private theorem embed_fraction (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] embed (scalarFraction a b) ≐ fraction a b := by
  have left := embed_from_representation _ _ _ (GaussianEuclideanDistanceName.fraction_represents a b hb)
  apply canonical_unique _ _ (scale a oneCode) b (embed_canonical _) (ofGaussian_canonical _ _ hb) hb
    _ (ofGaussian_represents _ _ hb)
  apply GaussianRationalHorner.represents_congr (.eqRefl _) _ (.eqRefl _) left
  apply GaussianRootAlgebra.equal_of_values
  · simp [RationalGaussianEmbedding.native, GaussianRootAlgebra.re_scale, oneCode, eval_re_code, ZT.toZ_ofNat]
  · simp [RationalGaussianEmbedding.native, GaussianRootAlgebra.im_scale, oneCode, eval_im_code, ZT.toZ_ofNat]

theorem read_norm (q : PTm n) : Γ ⊢[PRAAx] qnormSq q ≐ scalarFraction (normNum q) (normDen q) := by
  have hd := norm_den_positive (Γ := Γ) q
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (GaussianRationalMetric.qnormSq_canonical _)
    (RationalNormalForm.normalize_well_formed _ _ hd)
    (qnormSq_represents q _ _ (raw_den_positive q) (raw_represents q))
    (GaussianEuclideanDistanceName.fraction_represents _ _ hd) hd hd
  exact ZT.derive rfl

private theorem fraction_inverse (a b : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qmul (fraction b a) (fraction a b) ≐ qone := by
  let D := a*b
  let g := ComplexLogarithmRemainder.mul (scale b oneCode) (scale a oneCode)
  have hD := positive_product a b ha hb
  have rewrite : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (scale D oneCode) g := by
    apply GaussianRootAlgebra.equal_of_values
    all_goals
      simp only [D, g, GaussianRootAlgebra.re_scale, GaussianRootAlgebra.im_scale, GaussianRootAlgebra.re_mul,
        GaussianRootAlgebra.im_mul, oneCode, eval_re_code, eval_im_code, ZT.toZ_ofNat]
      ipra_simps
      ring
  have right := GaussianRationalHorner.represents_congr (.eqRefl _) rewrite (.eqRefl _)
    (GaussianRationalReciprocal.qone_represents_scaled (Γ := Γ) D)
  exact (GaussianIntegerFractionPowers.fraction_multiply _ _ _ _ ha hb).eqTrans
    (canonical_unique _ _ g D (ofGaussian_canonical _ _ hD) qone_canonical hD
      (ofGaussian_represents _ _ hD) right)

/-- The linear term used by the existing positive-rational logarithm
is exactly the real relative step plus the squared relative-step
correction. The formula uses the actual norm codes of both samples. -/
theorem norm_log_linear (q h A B : PTm n) (hq : Γ ⊢[PRAAx] canonical q)
    (hh : Γ ⊢[PRAAx] canonical h) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hl : Γ ⊢[PRAAx] lower q A B) : Γ ⊢[PRAAx]
    linear (normNum q) (normDen q) (normNum (qadd q h)) (normDen (qadd q h)) ≐ embed (correction q h) := by
  let a := normNum q
  let b := normDen q
  let Q := qadd q h
  let t := fraction a b
  let e := fraction b a
  let w := embed (add (scalarFraction one one) (correction q h))
  have hb := norm_den_positive (Γ := Γ) q
  have ha : Γ ⊢[PRAAx] le one a := norm_positive q A B hA hB hl
  have read (r : PTm n) : Γ ⊢[PRAAx] embed (qnormSq r) ≐ fraction (normNum r) (normDen r) :=
    (embed_congr (read_norm r)).eqTrans (embed_fraction _ _ (norm_den_positive r))
  have value : Γ ⊢[PRAAx] fraction (normNum Q) (normDen Q) ≐ qmul t w :=
    (read Q).eqSymm.eqTrans
      ((embed_congr (relative_norm_square q h A B hq hh hA hB hl)).eqTrans
        ((RationalGaussianEmbedding.embed_multiply _ _).eqTrans
          (qmul_congr (read q) (embed_congr (near_one_norm (relativeStep q h))))))
  have product : Γ ⊢[PRAAx] qmul e (fraction (normNum Q) (normDen Q)) ≐ w :=
    (qmul_congr (.eqRefl _) value).eqTrans
      ((qmul_associative e t w).eqSymm.eqTrans
        ((qmul_congr (fraction_inverse a b ha hb) (.eqRefl _)).eqTrans
          ((qmul_commutative qone w).eqTrans (qmul_one_right w (embed_canonical _)))))
  have subtract : Γ ⊢[PRAAx] qsub w qone ≐ embed (correction q h) :=
    (qsub_congr ((RationalGaussianEmbedding.embed_add _ _).eqTrans
      (qadd_congr RationalGaussianEmbedding.embed_one (.eqRefl _))) (.eqRefl _)).eqTrans
      (qadd_sub_cancel qone _ (embed_canonical _))
  exact (qmul_commutative _ e).eqTrans
    ((GaussianRationalRoundedPower.multiplication_difference e _ t).eqSymm.eqTrans
      ((qsub_congr product (fraction_inverse a b ha hb)).eqTrans subtract))

private theorem norm_source (q L : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] lower q one L) : Γ ⊢[PRAAx]
    source (normNum q) (normDen q) ⋏ le (normDen q) ((L*L)*normNum q) := by
  refine .andI (.andI (norm_positive q one L (le_refl one) hL h) (norm_den_positive q)) ?_
  have read := lower_to_cleared q (rawGaussian q) (rawDen q) one L
    (raw_den_positive q) hL (raw_represents q) h
  exact le_congr (by unfold normDen; ipra_ring) (.eqRefl _) read

/-- Compare two observations of the original positive-rational
logarithm of an affine norm with its exact local linear term.
The original cleared reciprocal margins pay the slope constant. -/
theorem paid_norm_log_step (p s q h C D L : PTm n)
    (hq : Γ ⊢[PRAAx] canonical q) (hh : Γ ⊢[PRAAx] canonical h)
    (hD : Γ ⊢[PRAAx] le one D) (hL : Γ ⊢[PRAAx] le one L)
    (hqB : Γ ⊢[PRAAx] bounded q two one) (hnB : Γ ⊢[PRAAx] bounded (qadd q h) two one)
    (hqL : Γ ⊢[PRAAx] lower q one L) (hnL : Γ ⊢[PRAAx] lower (qadd q h) one L)
    (step : Γ ⊢[PRAAx] bounded h C D) : Γ ⊢[PRAAx]
    distanceBounded (observed p s (normNum q) (normDen q) (normNum (qadd q h)) (normDen (qadd q h)))
      (embed (correction q h)) (budget p s (L*L) (num 4*C) D (one+two)) (denominator p s D) := by
  let Q := qadd q h
  have dist : Γ ⊢[PRAAx] distanceBounded Q q C D :=
    bound_congr (qadd_sub_cancel q h hh).eqSymm (.eqRefl _) (.eqRefl _) step
  have near := GaussianRationalNormSquareTransport.distance q Q two two C D hD hqB hnB
    (distance_symmetric Q q C D hD dist)
  have allowance : Γ ⊢[PRAAx] (two+two)*C ≐ num 4*C := by ipra_ring
  have norm := distance_congr (GaussianRationalNormSquareTransport.actual_squared_norm q)
    (GaussianRationalNormSquareTransport.actual_squared_norm Q) allowance (.eqRefl _) near
  have scalar := GaussianGammaRealValues.scalar_radius_of_embedded_distance _ _ _ _ hD norm
  have rho := RationalValueBounds.radius_congr (read_norm q) (read_norm Q) (.eqRefl _) (.eqRefl _) scalar
  have hq' := norm_source q L hL hqL
  have hn' := norm_source Q L hL hnL
  have out := GaussianPositiveRationalLogarithmSignedIncrement.original_observations_of_radius
    p s (normNum q) (normDen q) (normNum Q) (normDen Q) (L*L) (num 4*C) D
    hq'.andE₁ hn'.andE₁ hD hq'.andE₂ hn'.andE₂ rho
  exact distance_congr (.eqRefl _) (norm_log_linear q h one L hq hh (le_refl one) hL hqL) (.eqRefl _) (.eqRefl _) out

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorLogStep
