import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalLogDerivativeKernel
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.GaussianRationalOrbitMoments

/-! Finite polynomials approximate the complex derivative kernel on the selected circle. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativeSeries

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul qmul_canonical)
open GaussianRationalMetric (qsub qnegative qnormSq bounded distanceBounded)
open GaussianRationalReciprocal (qone reciprocal power bounded_power
  bounded_negative bounded_product bounded_product_one_left bounded_sum bound_congr)
open GaussianRationalPowerAlgebra (norm_one unit_bounded qmul_commutative qmul_shuffle)
open GaussianRationalConjugation (point point_bound)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qadd_sub_cancel)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalDistanceOrder (reversed_difference)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalOrbitMoments (powerSum telescope)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEuclideanDistanceName (fraction)
open RetainedHorizontalLogDerivativeKernel (kernel kernel_bound kernel_gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def argument (ξ z : PTm n) : PTm n := qmul z (point ξ)

def partialKernel (ξ z m : PTm n) : PTm n :=
  let g := qmul (point ξ) (powerSum (argument ξ z) m)
  qmul (qmul (radiusPoint two one) ξ) (qmul g g)

private theorem unit_product (ξ : PTm n) (hξ : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one) :
    Γ ⊢[PRAAx] qmul ξ (point ξ) ≐ qone :=
  (GaussianRationalNormSquareTransport.actual_squared_norm ξ).eqTrans
    ((RationalGaussianEmbedding.embed_congr hξ).eqTrans RationalGaussianEmbedding.embed_one)

/-- The polynomial kernel has a single conjugate-orbit shift and two
geometric sums in the normalized argument. -/
theorem partial_kernel_series (ξ z m : PTm n)
    (hξ : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one) :
    let s := powerSum (argument ξ z) m
    Γ ⊢[PRAAx] partialKernel ξ z m ≐ qmul (qmul (radiusPoint two one) (point ξ)) (qmul s s) := by
  let c := radiusPoint (two : PTm n) one
  let u := point ξ
  let s := powerSum (argument ξ z) m
  have shift : Γ ⊢[PRAAx] qmul (qmul c ξ) (qmul u u) ≐ qmul c u :=
    (qmul_shuffle c ξ u u).eqTrans
      ((qmul_congr (.eqRefl _) (unit_product ξ hξ)).eqTrans
        (qmul_one_right _ (qmul_canonical _ _)))
  exact (qmul_congr (.eqRefl _) (qmul_shuffle u s u s)).eqTrans
    ((qmul_associative (qmul c ξ) (qmul u u) (qmul s s)).eqSymm.eqTrans
      (qmul_congr shift (.eqRefl _)))

private theorem one_sub_telescope (w m : PTm n) :
    Γ ⊢[PRAAx] qmul (qsub qone w) (powerSum w m) ≐ qsub qone (power w m) := by
  let d := qsub w qone
  let s := powerSum w m
  have e : Γ ⊢[PRAAx] qmul d s ≐ qsub (power w m) qone :=
    (qmul_commutative d s).eqTrans (telescope w m)
  have neg : Γ ⊢[PRAAx] qnegative (qmul d s) ≐ qnegative (qsub (power w m) qone) := by
    ipra_congr (qnegative (var 0) : PTm 1) with [e]
  exact (qmul_congr (reversed_difference w qone).eqSymm (.eqRefl s)).eqTrans
    ((GaussianInverseBinomialRows.negative_product d s).eqSymm.eqTrans
      (neg.eqTrans (reversed_difference (power w m) qone)))

/-- Exact omitted-tail factor for the squared finite geometric series. -/
theorem partial_kernel_identity (ξ z m : PTm n)
    (hξ : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one)
    (hz : Γ ⊢[PRAAx] bounded z (num 19) (num 20)) :
    let t := qsub qone (power (argument ξ z) m)
    Γ ⊢[PRAAx] partialKernel ξ z m ≐ qmul (kernel ξ z) (qmul t t) := by
  let w := argument ξ z
  let d := qsub ξ z
  let r := reciprocal d
  let s := powerSum w m
  let g := qmul (point ξ) s
  let t := qsub qone (power w m)
  have h20 : Γ ⊢[PRAAx] le one (num 20 : PTm n) := Common.one_le_succ (num 19)
  have gap := kernel_gap ξ z hξ hz
  have inv : Γ ⊢[PRAAx] qmul r d ≐ qone :=
    (qmul_commutative r d).eqTrans
      (GaussianRationalLowerBounds.reciprocal_identity_of_lower d one (num 20) (le_refl one) h20 gap)
  have atArg : Γ ⊢[PRAAx] qmul d (point ξ) ≐ qsub qone w :=
    ((qmul_commutative d (point ξ)).eqTrans
      ((multiplication_difference (point ξ) ξ z).eqSymm.eqTrans
        (qsub_congr
          ((qmul_commutative (point ξ) ξ).eqTrans (unit_product ξ hξ))
          (qmul_commutative (point ξ) z))))
  have reading : Γ ⊢[PRAAx] qmul d g ≐ t :=
    (qmul_associative d (point ξ) s).eqSymm.eqTrans
      ((qmul_congr atArg (.eqRefl s)).eqTrans (one_sub_telescope w m))
  have value : Γ ⊢[PRAAx] g ≐ qmul r t :=
    ((qmul_one_right g (qmul_canonical _ _)).eqSymm.eqTrans
      (qmul_commutative g qone)).eqTrans
      ((qmul_congr inv.eqSymm (.eqRefl g)).eqTrans
        ((qmul_associative r d g).eqTrans (qmul_congr (.eqRefl r) reading)))
  exact (qmul_congr (.eqRefl _) ((qmul_congr value value).eqTrans (qmul_shuffle r t r t))).eqTrans
    (qmul_associative _ _ _).eqSymm

/-- Squaring the finite geometric series costs a fixed factor in the
kernel error while preserving its effective geometric decay. -/
theorem partial_kernel_error (ξ z m : PTm n)
    (hξ : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one)
    (hz : Γ ⊢[PRAAx] bounded z (num 19) (num 20)) :
    Γ ⊢[PRAAx] distanceBounded (partialKernel ξ z m) (kernel ξ z)
      (num 2400*pw (num 19) m) (pw (num 20) m) := by
  let w := argument ξ z
  let p := power w m
  let t := qsub qone p
  let K := kernel ξ z
  let D := pw (num 20) m
  let B := pw (num 19) m
  have h20 : Γ ⊢[PRAAx] le one (num 20 : PTm n) := Common.one_le_succ (num 19)
  have hD : Γ ⊢[PRAAx] le one D := BlockChain.one_le_pw' h20 m
  have hu := unit_bounded (Γ := Γ) ξ hξ
  have hOne : Γ ⊢[PRAAx] bounded qone one one := unit_bounded qone norm_one
  have hw : Γ ⊢[PRAAx] bounded w (num 19) (num 20) :=
    bound_congr (.eqRefl _) (Common.mul_one_right _) (Common.mul_one_right _)
      (bounded_product z (point ξ) (num 19) (num 20) one one h20 (le_refl one) hz
        (point_bound ξ one one (le_refl one) hu))
  have wp : Γ ⊢[PRAAx] bounded p B D := bounded_power w (num 19) (num 20) m h20 hw
  have small : Γ ⊢[PRAAx] bounded w one one :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ h20 (le_refl one)
      (le_of_eq_add (d := one) (by ipra_ring)) hw
  have pOne : Γ ⊢[PRAAx] bounded p one one :=
    bound_congr (.eqRefl _) (pw_base_one m) (pw_base_one m)
      (bounded_power w one one m (le_refl one) small)
  have bt : Γ ⊢[PRAAx] bounded t two one :=
    bound_congr (.eqRefl _) (by ipra_ring) (by ipra_ring)
      (bounded_sum qone (qnegative p) one one one one (le_refl one) (le_refl one) hOne
        (bounded_negative p one one (le_refl one) pOne))
  have read : Γ ⊢[PRAAx] qsub t qone ≐ qnegative p :=
    qadd_sub_cancel qone (qnegative p) (GaussianRationalMetric.qnegative_canonical p)
  have dt := bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (bounded_negative p B D hD wp)
  have L := bounded_product (qsub t qone) t B D two one hD (le_refl one) dt bt
  have L' := bound_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right D) L
  have R := bounded_product_one_left hD hOne dt
  have sum := GaussianRationalPowerDifference.bounded_sum_same _ _ _ _ _ hD L' R
  have squareDiff : Γ ⊢[PRAAx] qsub (qmul t t) qone ≐
      qadd (qmul (qsub t qone) t) (qmul qone (qsub t qone)) :=
    (qsub_congr (.eqRefl _) (qmul_one_right qone GaussianRationalSyntheticDivision.qone_canonical).eqSymm).eqTrans
      (GaussianRationalPowerDifference.product_difference t qone t qone)
  have sb := bound_congr squareDiff.eqSymm (.eqRefl _) (.eqRefl _) sum
  have last : Γ ⊢[PRAAx] qsub (partialKernel ξ z m) K ≐ qmul K (qsub (qmul t t) qone) :=
    (qsub_congr (partial_kernel_identity ξ z m hξ hz)
      (qmul_one_right K (qmul_canonical _ _)).eqSymm).eqTrans (multiplication_difference K _ _)
  exact bound_congr last.eqSymm (by dsimp only [B]; ipra_ring) (.eqRefl _)
    (bounded_product_one_left hD (kernel_bound ξ z hξ hz) sb)

def order (k : PTm n) : PTm n := num 14*(k+num 12)

private theorem order_pays (k : PTm n) :
    Γ ⊢[PRAAx] le ((num 2400*pw (num 19) (order k))*pw two k) (pw (num 20) (order k)) := by
  let r := k+num 12
  have block : Γ ⊢[PRAAx] le (two*pw (num 19) (num 14)) (pw (num 20) (num 14)) :=
    le_congr (congrMul (.eqRefl two) (pw_numeral 19 14)).eqSymm (pw_numeral 20 14).eqSymm
      (le_of_eq_add (d := num 40386628434231758) (by ipra_ring))
  have powered : Γ ⊢[PRAAx] le (pw two r*pw (num 19) (order k)) (pw (num 20) (order k)) :=
    le_congr ((pw_mul_bases two (pw (num 19) (num 14)) r).eqTrans
      (congrMul (.eqRefl _) (pw_pow (num 19) (num 14) r))) (pw_pow (num 20) (num 14) r)
      (pw_le_pw r block)
  have initial : Γ ⊢[PRAAx] le (num 2400*pw two k) (pw two r) := by
    have hr : Γ ⊢[PRAAx] pw two r ≐ pw two k*num 4096 :=
      (pw_add two k (num 12)).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 12))
    exact le_congr (.eqRefl _) hr.eqSymm
      (le_of_eq_add (d := num 1696*pw two k) (by ipra_ring))
  have absorb := LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono initial
    (le_refl (pw (num 19) (order k)))
  exact le_trans (le_congr (by ipra_ring) (.eqRefl _) absorb) powered

/-- The degree for any requested precision is linear in that precision
and independent of the source polynomial degree. -/
theorem paid_kernel_error (ξ z k : PTm n)
    (hξ : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one)
    (hz : Γ ⊢[PRAAx] bounded z (num 19) (num 20)) :
    Γ ⊢[PRAAx] distanceBounded (partialKernel ξ z (order k)) (kernel ξ z) one (pw two k) :=
  GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _
    (pw_one_le (Common.one_le_succ (num 19)) (order k)) (pw_one_le (Common.one_le_succ one) k)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (order_pays k))
    (partial_kernel_error ξ z (order k) hξ hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativeSeries
