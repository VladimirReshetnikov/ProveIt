import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Kernel.RetainedPerronCommonPowerAtRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Kernel.RetainedPerronNumeratorPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterNamedNegativeAnchor

/-! Evaluate the common Perron numerator near its exact value on nonpositive integers. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronNumeratorAtInteger

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (oneCode scale)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianDeterminantSignTransport (negative_involution)
open GaussianNameArithmetic (product_distance)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den norm_from_distance_same)
open GaussianRationalHorner (canonical evaluate ofGaussian_canonical qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qnegative qnegative_canonical qsub)
open GaussianRationalNaturalScale (naturalPoint natural_point_add natScale_as_product)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_product_one)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qmul_congr qsub_congr)
open RawCharacterCommonTaylorRow (commonRow)
open RawCharacterNamedAnchorExponential (anchor_exponential inversePower)
open RawCharacterNamedNegativeAnchor (negative_anchor_exponential)
open RawCharacterTaylorMeshRetiming (inverse_power_bound)
open RetainedKernelNumeratorPolynomial (mesh degreeCount)
open RetainedPerronCommonPowerAtRadius (common_power_against_constant common_row_argument_congr)
open RetainedPerronNumeratorPolynomial (numeratorBuffer numerator_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The two factor comparisons use exactly the common numerator buffer
used on the physical right edge and on both closing contours. -/
theorem numerator_at_nonpositive_integer (p B N a G V : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hV : Γ ⊢[PRAAx] le (a+two) V) :
    let j := mesh p G V
    let M := degreeCount p G V
    let z := qnegative (naturalPoint a)
    let C := pw B (num 3)
    let D := pw N a
    let b := qmul (naturalPoint C) (inversePower (two+a) B)
    let v := naturalPoint D
    Γ ⊢[PRAAx] distanceBounded (evaluate (numeratorBuffer j M B N) z) (qmul b v)
      ((num 4*C)*(D+num 4)+C*num 4) (unit p) := by
  intro j M z C D b v
  let x := naturalPoint a
  let t := naturalPoint (n := n) two
  let w := naturalPoint (two+a)
  let u := commonRow j M N two (qsub z t)
  let f := commonRow j M B two (qnegative z)
  let q := qmul (naturalPoint C) f
  have cx : Γ ⊢[PRAAx] canonical x := ofGaussian_canonical (scale a oneCode) one (le_refl one)
  have cw : Γ ⊢[PRAAx] canonical w := ofGaussian_canonical (scale (two+a) oneCode) one (le_refl one)
  have plus : Γ ⊢[PRAAx] qadd t x ≐ w := natural_point_add two a
  have shift : Γ ⊢[PRAAx] qsub w t ≐ x :=
    (qsub_congr plus.eqSymm (.eqRefl t)).eqTrans (qadd_sub_cancel t x cx)
  have positiveDisk : Γ ⊢[PRAAx] bounded (qsub w t) V one :=
    bound_congr shift.eqSymm (.eqRefl V) (.eqRefl one)
      (bounded_radius_mono_one (le_trans (le_add_right a two) hV) (natural_point_bound a))
  have negativeDisk : Γ ⊢[PRAAx] bounded (qsub z t) V one :=
    bounded_radius_mono_one hV (bounded_sum_same z (qnegative t) a two one (le_refl one)
      (bounded_negative x a one (le_refl one) (natural_point_bound a))
      (bounded_negative t two one (le_refl one) (natural_point_bound two)))
  have pos := common_power_against_constant p B two w G V (inversePower (two+a) B)
    hB hBG cw positiveDisk (anchor_exponential B (two+a) hB)
  have neg : Γ ⊢[PRAAx] distanceBounded u v (num 4) (unit p) :=
    common_power_against_constant p N two z G V v hN hNG (qnegative_canonical x)
      negativeDisk (negative_anchor_exponential N a hN)
  have align : Γ ⊢[PRAAx] qsub w t ≐ qnegative z := shift.eqTrans (negative_involution x cx).eqSymm
  have powerError : Γ ⊢[PRAAx] distanceBounded f (inversePower (two+a) B) (num 4) (unit p) :=
    distance_congr (common_row_argument_congr j M B two align) (.eqRefl _) (.eqRefl _) (.eqRefl _) pos
  have hp := unit_positive (Γ := Γ) p
  have distanceQ : Γ ⊢[PRAAx] distanceBounded q b (num 4*C) (unit p) :=
    distance_congr (.eqRefl _) (.eqRefl _) (mul_comm C (num 4)) (.eqRefl _)
      (distance_mul_left_one hp (natural_point_bound C) powerError)
  have bBound : Γ ⊢[PRAAx] bounded b C one :=
    bound_congr (.eqRefl _) (Common.mul_one_right C) (.eqRefl _)
      (bounded_product_one (natural_point_bound C) (inverse_power_bound (two+a) B hB))
  have uBound : Γ ⊢[PRAAx] bounded u (D+num 4) one :=
    bound_congr (.eqRefl _) (add_comm (num 4) D) (.eqRefl _)
      (norm_from_distance_same (le_refl one)
        (distance_radius_mono_den (le_refl one) hp neg) (natural_point_bound D))
  have hM : Γ ⊢[PRAAx] le one M := le_trans (Common.one_le_succ p) (le_add_right _ _)
  have read : Γ ⊢[PRAAx] evaluate (numeratorBuffer j M B N) z ≐ qmul q u :=
    (numerator_at j M B N z hM).eqTrans (qmul_congr (natScale_as_product C f) (.eqRefl u))
  exact distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (product_distance q b u v (num 4*C) (num 4) (unit p) (D+num 4) C hp distanceQ neg uBound bBound)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronNumeratorAtInteger
