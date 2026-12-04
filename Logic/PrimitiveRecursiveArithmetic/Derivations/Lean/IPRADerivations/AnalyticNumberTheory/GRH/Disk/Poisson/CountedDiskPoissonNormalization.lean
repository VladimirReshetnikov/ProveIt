import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonArithmetic
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonSeries
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalNormSquareTransport

/-! # The Fourier coordinate of the counted disk -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonNormalization

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open CountedDiskPoissonArithmetic (circleNumerator queryNumerator cleared_radii denominator_lower
  kernel kernelNumerator kernelDenominator rational_kernel_bounds)
open ComplexLogarithmRemainder (normSq normSq_eval normSq_mul mul add scale oneCode zeroCode)
open GaussianRootAlgebra (sub equal equal_of_values re_sub im_sub re_mul im_mul
  re_scale im_scale re_one im_one re_zero im_zero re_add im_add)
open GaussianRationalReciprocal (conjugate norm_conjugate re_conjugate im_conjugate qone)
open GaussianRationalHorner (ofGaussian ofGaussian_represents ofGaussian_canonical qmul qadd qzero
  qmul_canonical qmul_represents qadd_represents canonical_unique represents_congr positive_product represents)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalMetric (qnormSq bounded bounded_iff qsub qsub_represents)
open GaussianRationalLowerBounds (lower lower_from_representation)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open RationalGaussianEmbedding (embed native embed_from_representation embed_canonical)
open GaussianRationalSyntheticDivision (qmul_congr qone_canonical)
open GaussianRationalConjugation (point point_represents)
open GaussianRationalMetric (qsub_canonical)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle power_product)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents natural_product_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Actual coordinate `v*conj(u)/|u|²` from the common Gaussian numerators. -/
def normalize (u v : PTm n) : PTm n :=
  ofGaussian (mul (queryNumerator u v) (conjugate (circleNumerator u v)))
    (normSq (circleNumerator u v))

private theorem circle_norm_positive {U E : PTm n} (hE : Γ ⊢[PRAAx] le one E)
    (hU : Γ ⊢[PRAAx] normSq U ≐ num 196*(E*E)) : Γ ⊢[PRAAx] le one (normSq U) :=
  le_congr (.eqRefl _) hU.eqSymm
    (positive_product _ _ (Common.one_le_succ (num 195)) (positive_product _ _ hE hE))

/-- The normalized Fourier argument times the circle point recovers the
query, with the original raw input normalized by multiplication by one. -/
theorem normalize_mul_circle (u v : PTm n)
    (hu : Γ ⊢[PRAAx] qnormSq u ≐ fraction (num 196) one)
    (hv : Γ ⊢[PRAAx] bounded v (num 12) one) :
    Γ ⊢[PRAAx] qmul (normalize u v) u ≐ qmul v qone := by
  let E := rawDen u*rawDen v
  let U := circleNumerator u v
  let V := queryNumerator u v
  let L := normSq U
  have hE : Γ ⊢[PRAAx] le one E :=
    positive_product _ _ (raw_den_positive u) (raw_den_positive v)
  have hU : Γ ⊢[PRAAx] L ≐ num 196*(E*E) := (cleared_radii u v hu hv).andE₁
  have hL : Γ ⊢[PRAAx] le one L := circle_norm_positive hE hU
  have repU : Γ ⊢[PRAAx] represents u U E :=
    GaussianRationalHorner.represents_rescale _ _ _ _ (GaussianRationalL1.raw_represents u)
  have repV : Γ ⊢[PRAAx] represents v V E :=
    GaussianRationalSyntheticDivision.rescale_to _ _ _ _ _ (GaussianRationalL1.raw_represents v) (mul_comm _ _)
  have qrep : Γ ⊢[PRAAx] represents (normalize u v) (mul V (conjugate U)) L :=
    ofGaussian_represents _ _ hL
  have mulRep := qmul_represents _ u _ U L E hL hE qrep repU
  have circleProduct : Γ ⊢[PRAAx]
      equal (mul (mul V (conjugate U)) U) (mul V (scale L oneCode)) := by
    dsimp only [L]
    apply equal_of_values <;> simp only [re_mul, im_mul, re_conjugate, im_conjugate, re_scale,
      im_scale, re_one, im_one, normSq_eval] <;> ring
  have ordinary := qmul_represents v qone V (scale L oneCode) E L hE hL repV
    (GaussianRationalReciprocal.qone_represents_scaled L)
  exact canonical_unique _ _ _ _ (qmul_canonical _ _) (qmul_canonical _ _)
    (positive_product L E hL hE)
    (represents_congr (.eqRefl _) circleProduct (.eqRefl _) mulRep)
    (represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) (mul_comm E L) ordinary)

/-- Read the normalized Fourier argument at an exact radius-fourteen sample. -/
theorem normalized_fourier_argument (u v ξ : PTm n)
    (hu : Γ ⊢[PRAAx] qnormSq u ≐ fraction (num 196) one)
    (hv : Γ ⊢[PRAAx] bounded v (num 12) one)
    (hξ : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one)
    (hshape : Γ ⊢[PRAAx] u ≐ qmul (naturalPoint (num 14)) ξ) :
    Γ ⊢[PRAAx] normalize u v ≐ qmul (qmul v (ofGaussian oneCode (num 14))) (point ξ) := by
  let R : PTm n := num 14
  let c := ofGaussian oneCode R
  let w := qmul c (point ξ)
  let z := normalize u v
  have hR : Γ ⊢[PRAAx] le one R := Common.one_le_succ (num 13)
  have radiusInv : Γ ⊢[PRAAx] qmul (naturalPoint R) c ≐ qone := by
    have raw := qmul_represents (naturalPoint R) c (scale R oneCode) oneCode one R (le_refl one) hR
      (natural_point_represents (Γ := Γ) R) (ofGaussian_represents _ _ hR)
    exact canonical_unique _ _ _ R (qmul_canonical _ _) qone_canonical hR
      (represents_congr (.eqRefl _) (natural_product_value R oneCode) (one_mul R) raw)
      (GaussianRationalReciprocal.qone_represents_scaled R)
  have unitInv : Γ ⊢[PRAAx] qmul ξ (point ξ) ≐ qone :=
    (GaussianRationalNormSquareTransport.actual_squared_norm ξ).eqTrans
      ((RationalGaussianEmbedding.embed_congr hξ).eqTrans RationalGaussianEmbedding.embed_one)
  have unwinds : Γ ⊢[PRAAx] qmul u w ≐ qone :=
    (qmul_congr hshape (.eqRefl w)).eqTrans ((qmul_shuffle (naturalPoint R) ξ c (point ξ)).eqTrans
      ((qmul_congr radiusInv unitInv).eqTrans (qmul_one_right _ qone_canonical)))
  have e := positive_product _ _ (raw_den_positive (Γ := Γ) u) (raw_den_positive v)
  have canonical : Γ ⊢[PRAAx] GaussianRationalHorner.canonical z :=
    ofGaussian_canonical _ _ (circle_norm_positive e (cleared_radii u v hu hv).andE₁)
  have cancel : Γ ⊢[PRAAx] qmul (qmul z u) w ≐ z :=
    (qmul_associative z u w).eqTrans
      ((qmul_congr (.eqRefl _) unwinds).eqTrans (qmul_one_right z canonical))
  have group : Γ ⊢[PRAAx] qmul (qmul v qone) w ≐ qmul (qmul v c) (point ξ) :=
    (qmul_associative v qone w).eqTrans
      ((qmul_congr (.eqRefl v) ((qmul_commutative qone w).eqTrans (qmul_one_right w (qmul_canonical _ _)))).eqTrans
        (qmul_associative v c (point ξ)).eqSymm)
  have value : Γ ⊢[PRAAx] z ≐ qmul (qmul v c) (point ξ) :=
    cancel.eqSymm.eqTrans ((qmul_congr (normalize_mul_circle u v hu hv) (.eqRefl w)).eqTrans group)
  exact value

/-- Separate the query and angular factors in a Fourier power on the radius-14 circle. -/
theorem normalized_angular_power (u v ξ j : PTm n)
    (hu : Γ ⊢[PRAAx] qnormSq u ≐ fraction (num 196) one)
    (hv : Γ ⊢[PRAAx] bounded v (num 12) one)
    (hξ : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one)
    (hshape : Γ ⊢[PRAAx] u ≐ qmul (naturalPoint (num 14)) ξ) :
    Γ ⊢[PRAAx] GaussianRationalReciprocal.power (normalize u v) j ≐
      qmul (GaussianRationalReciprocal.power (qmul v (ofGaussian oneCode (num 14))) j)
        (point (GaussianRationalReciprocal.power ξ j)) := by
  let c : PTm n := ofGaussian oneCode (num 14)
  let z := normalize u v
  have value := normalized_fourier_argument u v ξ hu hv hξ hshape
  have powers : Γ ⊢[PRAAx] GaussianRationalReciprocal.power z j ≐
      GaussianRationalReciprocal.power (qmul (qmul v c) (point ξ)) j := by
    ipra_congr (GaussianRationalReciprocal.power (var 0) (var 1) : PTm 2) with [value, .eqRefl j]
  exact powers.eqTrans ((power_product (qmul v c) (point ξ) j).eqTrans
    (qmul_congr (.eqRefl _) (GaussianRationalConjugation.point_power ξ j).eqSymm))

private theorem squared_mul_conj (a b : PTm n) : Γ ⊢[PRAAx]
    normSq (mul a (conjugate b)) ≐ normSq a*normSq b :=
  (normSq_mul a _).eqTrans (congrMul (.eqRefl _) (norm_conjugate b))

private theorem squared_sub_swap (a b : PTm n) : Γ ⊢[PRAAx]
    normSq (sub a b) ≐ normSq (sub b a) := by
  apply deriveNat
  simp only [normSq_eval, re_sub, im_sub]
  ring

private theorem difference_product (u v : PTm n) : Γ ⊢[PRAAx]
    equal (sub (mul v (conjugate u)) (scale (normSq u) oneCode))
      (mul (sub v u) (conjugate u)) := by
  apply equal_of_values <;>
    simp only [re_sub, im_sub, re_mul, im_mul, re_conjugate, im_conjugate, re_scale, im_scale,
      re_one, im_one, normSq_eval] <;> ring

/-- The Harnack radii pay both numerical guards of the finite Fourier estimate. -/
theorem normalized_bounds (u v : PTm n)
    (hu : Γ ⊢[PRAAx] qnormSq u ≐ fraction (num 196) one)
    (hv : Γ ⊢[PRAAx] bounded v (num 12) one) :
    Γ ⊢[PRAAx] bounded (normalize u v) (num 6) (num 7) ⋏
      lower (qsub (normalize u v) qone) one (num 7) := by
  let E := rawDen u*rawDen v
  let U := circleNumerator u v
  let V := queryNumerator u v
  let L := normSq U
  let z := normalize u v
  have hE : Γ ⊢[PRAAx] le one E :=
    positive_product _ _ (raw_den_positive u) (raw_den_positive v)
  have hU : Γ ⊢[PRAAx] L ≐ num 196*(E*E) := (cleared_radii u v hu hv).andE₁
  have hV : Γ ⊢[PRAAx] le (normSq V) (num 144*(E*E)) := (cleared_radii u v hu hv).andE₂
  have hL : Γ ⊢[PRAAx] le one L := circle_norm_positive hE hU
  have h7 : Γ ⊢[PRAAx] le one (num 7) := Common.one_le_succ (num 6)
  have rep : Γ ⊢[PRAAx] represents z (mul V (conjugate U)) L :=
    ofGaussian_represents _ _ hL
  have distance : Γ ⊢[PRAAx] le (num 4*(E*E)) (normSq (sub V U)) :=
    le_congr (.eqRefl _) (squared_sub_swap U V) (denominator_lower U V E hU hV)
  refine .andI ((bounded_iff _ _ _ _ _ hL h7 rep).iffMpr ?_) ?_
  · have mulBound := le_mul_mono (mul_le_mul_left (num 7*num 7) hV) (le_refl L)
    exact le_congr
      ((show Γ ⊢[PRAAx] ((num 7*num 7)*normSq V)*L ≐ (num 7*num 7)*(normSq V*L)
          by ipra_ring).eqTrans (congrMul (.eqRefl _) (squared_mul_conj V U).eqSymm))
      ((show Γ ⊢[PRAAx] ((num 7*num 7)*(num 144*(E*E)))*L ≐
          num 6*num 6*((num 196*(E*E))*L) by ipra_ring).eqTrans
        (congrMul (.eqRefl _) (congrMul hU.eqSymm (.eqRefl L)))) mulBound
  · have repD : Γ ⊢[PRAAx] represents (qsub z qone) (mul (sub V U) (conjugate U)) L :=
      represents_congr (.eqRefl _) (difference_product U V) (.eqRefl _)
        (qsub_represents _ _ _ _ L hL rep (GaussianRationalReciprocal.qone_represents_scaled L))
    apply lower_from_representation _ _ _ _ _ hL h7 repD
    have mulBound := le_mul_mono (mul_le_mul_left (num 7*num 7) distance) (le_refl L)
    exact le_congr
      ((show Γ ⊢[PRAAx] ((num 7*num 7)*(num 4*(E*E)))*L ≐ (num 196*(E*E))*L
          by ipra_ring).eqTrans ((congrMul hU.eqSymm (.eqRefl L)).eqTrans (by ipra_ring)))
      ((show Γ ⊢[PRAAx] ((num 7*num 7)*normSq (sub V U))*L ≐ (num 7*num 7)*(normSq (sub V U)*L)
          by ipra_ring).eqTrans (congrMul (.eqRefl _) (squared_mul_conj (sub V U) U).eqSymm)) mulBound

/-- At the original disk radii the error is bounded by `14 (6/7)^m`. -/
theorem normalized_finite_error (u v m : PTm n)
    (hu : Γ ⊢[PRAAx] qnormSq u ≐ fraction (num 196) one)
    (hv : Γ ⊢[PRAAx] bounded v (num 12) one) :
    Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded
      (CountedDiskPoissonSeries.finiteValue (normalize u v) m)
      (CountedDiskPoissonSeries.kernelValue (normalize u v))
      (num 14*pw (num 6) m) (pw (num 7) m) := by
  have both := normalized_bounds u v hu hv
  have h7 : Γ ⊢[PRAAx] le one (num 7) := Common.one_le_succ (num 6)
  exact GaussianRationalReciprocal.bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (CountedDiskPoissonSeries.finite_error _ m (num 6) (num 7) (num 7) h7 h7 both.andE₁ both.andE₂)

private theorem reciprocal_product (u v : PTm n) : Γ ⊢[PRAAx]
    equal (mul (mul (sub v u) (conjugate u)) (mul u (conjugate (sub u v))))
      (sub zeroCode (scale (normSq u*normSq (sub u v)) oneCode)) := by
  apply equal_of_values <;>
    simp only [re_sub, im_sub, re_mul, im_mul, re_conjugate, im_conjugate, re_scale, im_scale,
      re_zero, im_zero, re_one, im_one, IPRA.Q.mk_mul, map_mul, normSq_eval] <;> ring

private theorem numerator_reading (u v N : PTm n)
    (h : Γ ⊢[PRAAx] normSq u ≐ normSq v+N) :
    Γ ⊢[PRAAx] equal
      (sub (add (mul u (conjugate (sub u v))) (conjugate (mul u (conjugate (sub u v)))))
        (scale (normSq (sub u v)) oneCode))
      (native (ZT.ofNat N)) := by
  have e := natEq h
  simp only [IPRA.Q.mk_add, map_add, normSq_eval] at e
  apply equal_of_values
  · simp only [re_sub, re_add, re_mul, im_sub, re_conjugate, im_conjugate, re_scale, re_one,
      normSq_eval, native, ComplexLogarithmRemainder.eval_re_code, ZT.toZ_ofNat]
    linear_combination e
  · simp only [im_sub, im_add, im_mul, im_conjugate, re_conjugate, re_sub, im_scale, im_one,
      native, ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat, IPRA.Q.mk_zero, map_zero]
    ring

/-- Read the exact Fourier target as the original cleared rational kernel. -/
theorem kernel_identity (u v : PTm n)
    (hu : Γ ⊢[PRAAx] qnormSq u ≐ fraction (num 196) one)
    (hv : Γ ⊢[PRAAx] bounded v (num 12) one) :
    Γ ⊢[PRAAx] CountedDiskPoissonSeries.kernelValue (normalize u v) ≐ embed (kernel u v) := by
  let E := rawDen u*rawDen v
  let U := circleNumerator u v
  let V := queryNumerator u v
  let L := normSq U
  let D := kernelDenominator u v
  let N := kernelNumerator u v
  let g := mul U (conjugate (sub U V))
  let z := normalize u v
  let d := qsub z qone
  let y := ofGaussian g D
  let r := GaussianRationalReciprocal.reciprocal d
  let m : PTm n := qsub qzero qone
  have hE : Γ ⊢[PRAAx] le one E :=
    positive_product _ _ (raw_den_positive u) (raw_den_positive v)
  have hU : Γ ⊢[PRAAx] L ≐ num 196*(E*E) := (cleared_radii u v hu hv).andE₁
  have hV : Γ ⊢[PRAAx] le (normSq V) (num 144*(E*E)) := (cleared_radii u v hu hv).andE₂
  have hL : Γ ⊢[PRAAx] le one L := circle_norm_positive hE hU
  have hD : Γ ⊢[PRAAx] le one D := (rational_kernel_bounds u v hu hv).andE₁
  have hLD := positive_product L D hL hD
  have h7 : Γ ⊢[PRAAx] le one (num 7) := Common.one_le_succ (num 6)
  have repY : Γ ⊢[PRAAx] represents y g D := ofGaussian_represents _ _ hD
  have repDiff : Γ ⊢[PRAAx] represents d (mul (sub V U) (conjugate U)) L :=
    represents_congr (.eqRefl _) (difference_product U V) (.eqRefl _)
      (qsub_represents _ _ _ _ L hL (ofGaussian_represents _ _ hL)
        (GaussianRationalReciprocal.qone_represents_scaled L))
  have repProd := qmul_represents d y _ _ L D hL hD repDiff repY
  have prod : Γ ⊢[PRAAx] qmul d y ≐ m :=
    canonical_unique _ _ _ _ (qmul_canonical _ _) (qsub_canonical _ _) hLD
      (represents_congr (.eqRefl _) (reciprocal_product U V) (.eqRefl _) repProd)
      (qsub_represents _ _ _ _ (L*D) hLD (GaussianRationalHorner.zero_represents _)
        (GaussianRationalReciprocal.qone_represents_scaled _))
  have inv : Γ ⊢[PRAAx] qmul r d ≐ qone :=
    (qmul_commutative r d).eqTrans
      (GaussianRationalLowerBounds.reciprocal_identity_of_lower _ one (num 7)
        (le_refl one) h7 (normalized_bounds u v hu hv).andE₂)
  have readY : Γ ⊢[PRAAx] CountedDiskPoissonSeries.geometricValue z ≐ y :=
    (qmul_congr (.eqRefl r) prod.eqSymm).eqTrans ((qmul_associative r d y).eqSymm.eqTrans
      ((qmul_congr inv (.eqRefl y)).eqTrans ((qmul_commutative qone y).eqTrans
        (qmul_one_right y (ofGaussian_canonical _ _ hD)))))
  have hVU : Γ ⊢[PRAAx] le (normSq V) L := le_trans hV
    (le_congr (.eqRefl _) hU.eqSymm
      (le_of_eq_add (d := num 52*(E*E)) (by ipra_ring)))
  have numerator : Γ ⊢[PRAAx] L ≐ normSq V+N := eq_add_of_le hVU
  have repSym := qsub_represents (qadd y (point y)) qone _ _ D hD
    (qadd_represents y (point y) g (conjugate g) D hD repY (point_represents y g D hD repY))
    (GaussianRationalReciprocal.qone_represents_scaled D)
  have symEq : Γ ⊢[PRAAx] qsub (qadd y (point y)) qone ≐ embed (kernel u v) :=
    canonical_unique _ _ _ _ (qsub_canonical _ _) (embed_canonical _) hD
      (represents_congr (.eqRefl _) (numerator_reading U V N numerator) (.eqRefl _) repSym)
      (embed_from_representation (kernel u v) (ZT.ofNat N) D (fraction_represents N D hD))
  exact (GaussianRationalSyntheticDivision.qsub_congr
    (GaussianRationalSyntheticDivision.qadd_congr readY (GaussianRationalConjugation.point_congr readY))
    (.eqRefl qone)).eqTrans symEq

/-- The finite Fourier code approximates the original rational evaluator. -/
theorem actual_kernel_finite_error (u v m : PTm n)
    (hu : Γ ⊢[PRAAx] qnormSq u ≐ fraction (num 196) one)
    (hv : Γ ⊢[PRAAx] bounded v (num 12) one) :
    Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded
      (CountedDiskPoissonSeries.finiteValue (normalize u v) m) (embed (kernel u v))
      (num 14*pw (num 6) m) (pw (num 7) m) :=
  GaussianRationalDistanceOrder.distance_congr (.eqRefl _) (kernel_identity u v hu hv)
    (.eqRefl _) (.eqRefl _) (normalized_finite_error u v m hu hv)

/-- Five additional powers pay one more binary place. The four extra
blocks absorb the initial factor of fourteen. -/
def order (k : PTm n) : PTm n := num 5*(k+num 4)

theorem order_pays (k : PTm n) :
    Γ ⊢[PRAAx] le ((num 14*pw (num 6) (order k))*pw two k) (pw (num 7) (order k)) := by
  let r := k+num 4
  have block : Γ ⊢[PRAAx] le (two*pw (num 6) (num 5)) (pw (num 7) (num 5)) :=
    le_congr (congrMul (.eqRefl two) (pw_numeral 6 5)).eqSymm (pw_numeral 7 5).eqSymm
      (le_of_eq_add (d := num 1255) (by ipra_ring))
  have powered : Γ ⊢[PRAAx] le (pw two r*pw (num 6) (order k)) (pw (num 7) (order k)) :=
    le_congr ((pw_mul_bases two (pw (num 6) (num 5)) r).eqTrans
      (congrMul (.eqRefl _) (pw_pow (num 6) (num 5) r))) (pw_pow (num 7) (num 5) r)
      (pw_le_pw r block)
  have initial : Γ ⊢[PRAAx] le (num 14*pw two k) (pw two r) := by
    have hr : Γ ⊢[PRAAx] pw two r ≐ pw two k*num 16 :=
      (pw_add two k (num 4)).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 4))
    exact le_congr (.eqRefl _) hr.eqSymm
      (le_of_eq_add (d := two*pw two k) (by ipra_ring))
  have absorb := le_mul_mono initial (le_refl (pw (num 6) (order k)))
  exact le_trans (le_congr (by ipra_ring) (.eqRefl _) absorb) powered

/-- Use the computed truncation order at any requested dyadic precision. -/
theorem actual_kernel_paid_error (u v k : PTm n)
    (hu : Γ ⊢[PRAAx] qnormSq u ≐ fraction (num 196) one)
    (hv : Γ ⊢[PRAAx] bounded v (num 12) one) :
    Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded
      (CountedDiskPoissonSeries.finiteValue (normalize u v) (order k)) (embed (kernel u v))
      one (pw two k) :=
  GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _
    (pw_one_le (Common.one_le_succ (num 6)) (order k)) (pw_one_le (Common.one_le_succ one) k)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (order_pays k))
    (actual_kernel_finite_error u v (order k) hu hv)

theorem actual_kernel_paid_error_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    ((qnormSq (var 2) ≐ fraction (num 196) one ⋏ bounded (var 1) (num 12) one) ⟶
      GaussianRationalMetric.distanceBounded
        (CountedDiskPoissonSeries.finiteValue (normalize (var 2) (var 1)) (order (var 0)))
        (embed (kernel (var 2) (var 1))) one (pw two (var 0))) :=
  closeUniv 3 (.impI (actual_kernel_paid_error _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonNormalization
