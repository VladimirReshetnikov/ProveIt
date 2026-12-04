import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterTaylorWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterGainDrop
import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalTravelScaling

/-!
# Absolute convergence weights on a wider Taylor disk

The existing outer-radius estimate is available at any positive
integral anchor. Reserving an integral part of the original anchor
therefore gives exactly that inverse power of the row number as a
majorant. In particular, reserving two gives an inverse-square bound
uniformly in the Taylor degree.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorWideWeight

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_represents radius_bounded radius_multiply radius_congr)
open GaussianRationalHorner (qmul canonical canonical_unique ofGaussian_canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle power_product)
open GaussianRationalReciprocal (power powerF bounded_power bound_congr bounded_product_one_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open NonprincipalOuterExponentialStep (outerScale outerScaleAt)
open NonprincipalOuterGainDrop (numerator denominator denominator_positive numerator_le_denominator)
open NonprincipalTaylorWeightBounds (weight)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def radiusNumerator (a : PTm n) : PTm n := num 128*a+num 127

def scaledWeight (p A j N z : PTm n) : PTm n := qmul (power z j) (weight p A j N)

ipra_subst radiusNumerator
ipra_subst scaledWeight

def radiusNumeratorAt (f : ℕ) (a : PTm n) : PTm n := succ (num f)*a+num f

ipra_subst radiusNumeratorAt [PTm.subst_num,ConciseIPRA.PTm.subst_succ]

private theorem outer_point_at (f : ℕ) (a : PTm n) :
    Γ ⊢[PRAAx] radiusPoint (radiusNumeratorAt f a) (succ (num f)) ≐ outerScaleAt (num f) a := by
  let p := radiusNumeratorAt f a
  let d : PTm n := succ (num f)
  let r := RationalCubeMidpoint.fraction p d
  have hd : Γ ⊢[PRAAx] le one d := Common.one_le_succ (num f)
  exact canonical_unique _ _ _ _ (ofGaussian_canonical _ _ hd) (RationalGaussianEmbedding.embed_canonical r) hd
    (radius_represents p d hd)
    (RationalGaussianEmbedding.embed_from_representation r _ _ (RationalCubeMidpoint.fraction_represents p d hd))

theorem rescale_point_at (f : ℕ) (a z : PTm n) (hf : Γ ⊢[PRAAx] le one (num f))
    (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumeratorAt f a) (succ (num f))) :
    let u := GaussianRationalTravelScaling.ratio (radiusNumeratorAt f a) (succ (num f)) z
    Γ ⊢[PRAAx] (qmul u (outerScaleAt (num f) a) ≐ z) ⋏ bounded u one one := by
  let p := radiusNumeratorAt f a
  let d : PTm n := succ (num f)
  let r := GaussianRationalTravelScaling.radius p d
  let i := GaussianRationalTravelScaling.inverse p d
  let u := qmul i z
  have hp : Γ ⊢[PRAAx] le one p :=
    le_trans hf (le_add_left (num f) (succ (num f)*a))
  have hd : Γ ⊢[PRAAx] le one d := Common.one_le_succ (num f)
  have hpd := positive_product p d hp hd
  have hi := GaussianRationalTravelScaling.inverse_radius p d hp hd
  have er := (qmul_commutative i r).eqSymm.eqTrans hi
  have back := GaussianRationalInvertibleNorm.qmul_roundtrip r i z er hc
  have prod := GaussianRationalReciprocal.bounded_product i z d p p d hp hd (radius_bounded d p hp) hz
  have unit : Γ ⊢[PRAAx] bounded u one one :=
    bounded_radius_mono _ _ _ _ _ hpd (le_refl one)
      (le_congr (by ipra_ring) (by ipra_ring) (le_refl (p*d))) prod
  exact .andI ((qmul_congr (.eqRefl u) (outer_point_at f a).eqSymm).eqTrans
    ((qmul_commutative u r).eqTrans back)) unit

theorem rescale_point (a z : PTm n) (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumerator a) (num 128)) :
    let u := GaussianRationalTravelScaling.ratio (radiusNumerator a) (num 128) z
    Γ ⊢[PRAAx] (qmul u (outerScale a) ≐ z) ⋏ bounded u one one :=
  rescale_point_at 127 a z (Common.one_le_succ (num 126)) hc hz

private theorem weight_split (p a e j N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] weight p (succ a+e) j N ≐ qmul (radiusPoint one (pw N e)) (weight p (succ a) j N) := by
  let A := succ a
  let E := pw N e
  let D := pw N A*fact j
  let W := pw N (A+e)*fact j
  have hD := positive_product _ _ (pw_one_le hN A) (GaussianRationalPolynomialExponential.factorial_positive j)
  have split : Γ ⊢[PRAAx] W ≐ E*D :=
    (congrMul (pw_add N A e) (.eqRefl _)).eqTrans (by dsimp only [E,D]; ipra_ring)
  have product : Γ ⊢[PRAAx] qmul (radiusPoint one E) (radiusPoint one D) ≐ radiusPoint one W :=
    (radius_multiply one E one D (pw_one_le hN e) hD).eqTrans (radius_congr (one_mul _) split.eqSymm)
  exact (qmul_congr product.eqSymm (.eqRefl _)).eqTrans (qmul_associative _ _ _)

theorem scaled_weight_decay (p a e j N z : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z (radiusNumerator a) (num 128)) :
    Γ ⊢[PRAAx] bounded (scaledWeight p (succ a+e) j N z) one (pw N e) := by
  let Q := GammaEulerConstantName.mesh p
  let E := pw N e
  let r := outerScale a
  let u := GaussianRationalTravelScaling.ratio (radiusNumerator a) (num 128) z
  let U := power u j
  let R := power r j
  let W := weight p (succ a) j N
  let F := radiusPoint one E
  have hE := pw_one_le hN e
  have cap := NonprincipalOuterTaylorWeight.literal_scaled_weight_bound p a j N hN
  have drop := numerator_le_denominator Q N (GammaEulerConstantName.mesh_positive p) hN
  have radial : Γ ⊢[PRAAx] bounded (qmul R W) one one :=
    bounded_radius_mono _ (numerator Q N) (denominator Q N) one one (denominator_positive Q N) (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm drop) cap
  have scale := rescale_point a z hc hz
  have hu : Γ ⊢[PRAAx] bounded U one one :=
    bound_congr (.eqRefl _) (pw_base_one j) (pw_base_one j) (bounded_power _ _ _ _ (le_refl one) scale.andE₂)
  have powerEq : Γ ⊢[PRAAx] power z j ≐ qmul U R :=
    (congrAp2 powerF (.eqRefl j) scale.andE₁.eqSymm).eqTrans (power_product u r j)
  have literal : Γ ⊢[PRAAx] scaledWeight p (succ a+e) j N z ≐ qmul (qmul U F) (qmul R W) :=
    (qmul_congr powerEq (weight_split p a e j N hN)).eqTrans (qmul_shuffle U R F W)
  exact bound_congr literal.eqSymm (one_mul one) (Common.mul_one_right E)
    (GaussianRationalReciprocal.bounded_product _ _ _ _ _ _ hE (le_refl one)
      (bound_congr (.eqRefl _) (one_mul one) (.eqRefl _)
        (bounded_product_one_left hE hu (radius_bounded one E hE))) radial)

theorem scaled_weight_inverse_square (p a j N z : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z (radiusNumerator a) (num 128)) :
    Γ ⊢[PRAAx] bounded (scaledWeight p (succ a+two) j N z) one (N*N) :=
  bound_congr (.eqRefl _) (.eqRefl _) (Common.pw_two N) (scaled_weight_decay p a two j N z hN hc hz)

/-- Restrict a scaled coefficient comparison to any canonical query
inside the same radial disk. -/
theorem contract_scaled_distance_at (f : ℕ) (a j z x y R D : PTm n)
    (hf : Γ ⊢[PRAAx] le one (num f)) (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z (radiusNumeratorAt f a) (succ (num f)))
    (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded (qmul (power (outerScaleAt (num f) a) j) x)
      (qmul (power (outerScaleAt (num f) a) j) y) R D) :
    Γ ⊢[PRAAx] distanceBounded (qmul (power z j) x) (qmul (power z j) y) R D := by
  let u := GaussianRationalTravelScaling.ratio (radiusNumeratorAt f a) (succ (num f)) z
  let v := power u j
  let w := power (outerScaleAt (num f) a) j
  have scale := rescale_point_at f a z hf hc hz
  have unit : Γ ⊢[PRAAx] bounded v one one :=
    bound_congr (.eqRefl _) (pw_base_one j) (pw_base_one j) (bounded_power _ _ _ _ (le_refl one) scale.andE₂)
  have powerEq : Γ ⊢[PRAAx] power z j ≐ qmul v w :=
    (congrAp2 powerF (.eqRefl j) scale.andE₁.eqSymm).eqTrans (power_product u (outerScaleAt (num f) a) j)
  have read (t : PTm n) : Γ ⊢[PRAAx] qmul v (qmul w t) ≐ qmul (power z j) t :=
    (qmul_associative _ _ _).eqSymm.eqTrans (qmul_congr powerEq.eqSymm (.eqRefl _))
  exact GaussianRationalDistanceOrder.distance_congr (read x) (read y) (.eqRefl _) (.eqRefl _)
    (GaussianRationalRoundedPower.multiply_distance_bound _ _ _ _ _ hD unit h)

theorem contract_scaled_distance (a j z x y R D : PTm n)
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z (radiusNumerator a) (num 128))
    (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded (qmul (power (outerScale a) j) x)
      (qmul (power (outerScale a) j) y) R D) :
    Γ ⊢[PRAAx] distanceBounded (qmul (power z j) x) (qmul (power z j) y) R D :=
  contract_scaled_distance_at 127 a j z x y R D (Common.one_le_succ (num 126)) hc hz hD h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorWideWeight
