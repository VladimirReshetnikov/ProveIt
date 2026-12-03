import IPRADerivations.Algebra.PowerDifference
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowerOrder
import IPRADerivations.Analysis.Polynomials.RootFinding.DominantTerms.DirectionSelection.GaussianDominantPairAlgebra
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder

/-! # Inverse power stability on the nonnegative Gaussian rational axis -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianNonnegativePowerDistance

open_ipra
open LeanProofs.IPRA.Algebra.PowerDifference (gd gd_succ gdF power_diff)
open LeanProofs.IPRA.AnalyticNumberTheory.LocalFactor (pw_mul_base)
open GaussianRationalReciprocal (power powerF)
open GaussianRationalHorner (canonical canonical_unique represents represents_congr represents_rescale
  ofGaussian_canonical positive_product)
open GaussianRationalMetric (bounded_difference_iff distanceBounded)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianPositiveRealArithmetic (positive numerator natural_representation)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_power_represents
  radius_numerator_norm)
open GaussianRootAlgebra (equal_of_values equal_refl normSq_equal re_scale im_scale re_sub im_sub)
open ComplexLogarithmRemainder (eval_re_code eval_im_code normSq scale)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- Subtracting smaller nonnegative bases before taking a positive power can
only decrease their powered gap. -/
theorem natural_gap_le (x y k : PTm n) (hyx : Γ ⊢[PRAAx] le y x)
    (hk : Γ ⊢[PRAAx] le one k) : Γ ⊢[PRAAx]
    le (pw (monus x y) k) (monus (pw x k) (pw y k)) := by
  let d := monus x y
  let G := gd y x k
  have ek := Common.pos_of_one_le hk
  have hstep : Γ ⊢[PRAAx] G ≐ y*gd y x (pred k)+pw x (pred k) :=
    (congrAp2 gdF ek (.eqRefl (pairT y x))).eqTrans (gd_succ y x (pred k))
  have hgd := le_congr (.eqRefl _) hstep.eqSymm (le_add_left _ _)
  have small := mul_le_mul_right d (le_trans (pw_le_pw (pred k) (Common.monus_le_self x y)) hgd)
  have ep := (congrAp2 powF ek (.eqRefl d)).eqTrans (pw_succ d (pred k))
  have eg : Γ ⊢[PRAAx] pw x k ≐ pw y k+d*G := by
    have subtract := natEq (eq_add_of_le hyx)
    have factor := natEq (power_diff (Γ := Γ) y x k)
    apply deriveNat
    dsimp only [d,G]
    ipra_simps
    linear_combination -factor + 𝔞(gd y x k)*subtract
  exact le_congr ep.eqSymm ((mul_comm G d).eqTrans (Common.monus_of_eq eg).eqSymm) small

private theorem axis_norm_gap (x y : PTm n) (hyx : Γ ⊢[PRAAx] le y x) : Γ ⊢[PRAAx]
    normSq (GaussianRootAlgebra.sub (radiusNumerator x) (radiusNumerator y)) ≐
      monus x y*monus x y := by
  refine (normSq_equal (b := radiusNumerator (monus x y)) ?_).eqTrans (radius_numerator_norm _)
  have e := natEq (eq_add_of_le hyx)
  apply equal_of_values
  · simp only [re_sub,radiusNumerator,eval_re_code,ZT.toZ_ofNat]
    simp only [Q.mk_add,map_add] at e
    linear_combination e
  · simp only [im_sub,radiusNumerator,eval_im_code,ZT.toZ_ofNat,Q.mk_zero,map_zero,sub_zero]

private theorem power_repr (z x D k : PTm n) (hz : Γ ⊢[PRAAx] canonical z)
    (hD : Γ ⊢[PRAAx] le one D) (r : Γ ⊢[PRAAx] represents z (radiusNumerator x) D) :
    Γ ⊢[PRAAx] represents (power z k) (radiusNumerator (pw x k)) (pw D k) :=
  represents_congr (congrAp2 powerF (.eqRefl _) (canonical_unique z (radiusPoint x D) _ D hz
    (ofGaussian_canonical _ _ hD) hD r (radius_represents x D hD))).eqSymm
      (equal_refl _) (.eqRefl _) (radius_power_represents x D k hD)

private theorem inverse_ordered (u v x y D k A B : PTm n)
    (hu : Γ ⊢[PRAAx] canonical u) (hv : Γ ⊢[PRAAx] canonical v)
    (hD : Γ ⊢[PRAAx] le one D) (hk : Γ ⊢[PRAAx] le one k) (hB : Γ ⊢[PRAAx] le one B)
    (ru : Γ ⊢[PRAAx] represents u (radiusNumerator x) D)
    (rv : Γ ⊢[PRAAx] represents v (radiusNumerator y) D) (hyx : Γ ⊢[PRAAx] le y x)
    (h : Γ ⊢[PRAAx] distanceBounded (power u k) (power v k) (pw A k) (pw B k)) :
    Γ ⊢[PRAAx] distanceBounded u v A B := by
  let g := monus (pw x k) (pw y k)
  let d := monus x y
  have hPow := (bounded_difference_iff _ _ _ _ _ _ _ (pw_one_le hD k) (pw_one_le hB k)
    (power_repr u x D k hu hD ru) (power_repr v y D k hv hD rv)).iffMp h
  have cle : Γ ⊢[PRAAx] le (pw B k*g) (pw A k*pw D k) := by
    apply Common.le_of_sq_le
    exact le_congr ((congrMul (.eqRefl _) (axis_norm_gap _ _ (pw_le_pw k hyx))).eqTrans (by ipra_ring))
      (by ipra_ring) hPow
  have main := le_trans (mul_le_mul_left (pw B k) (natural_gap_le x y k hyx hk)) cle
  have refl := RationalNonnegativePowerOrder.natural_power_order_reflect (B*d) (A*D) k hk
    (le_congr (pw_mul_base B d k).eqSymm (pw_mul_base A D k).eqSymm main)
  refine (bounded_difference_iff _ _ _ _ _ _ _ hD hB ru rv).iffMpr ?_
  have square := Common.mul_le_mul refl refl
  exact le_congr ((by ipra_ring : Γ ⊢[PRAAx] (B*d)*(B*d) ≐ (B*B)*(d*d)).eqTrans
    (congrMul (.eqRefl _) (axis_norm_gap x y hyx).eqSymm)) (by ipra_ring) square

private theorem axis_repr (z : PTm n) (hz : Γ ⊢[PRAAx] canonical z)
    (hp : Γ ⊢[PRAAx] positive z) : Γ ⊢[PRAAx]
    represents z (radiusNumerator (numerator (fstT z))) (denominatorOf (fstT z)) :=
  represents_congr (RationalGaussianEmbedding.canonical_axis_roundtrip z hz hp.andE₁)
    (equal_refl _) (.eqRefl _)
    (RationalGaussianEmbedding.embed_from_representation _ _ _ (natural_representation _ hp.andE₂))

private theorem axis_rescale (z x D E : PTm n) (h : Γ ⊢[PRAAx] represents z (radiusNumerator x) D) :
    Γ ⊢[PRAAx] represents z (radiusNumerator (x*E)) (D*E) := by
  apply represents_congr (.eqRefl _) _ (.eqRefl _) (represents_rescale z _ D E h)
  apply equal_of_values <;>
    simp only [re_scale,im_scale,radiusNumerator,eval_re_code,eval_im_code,ZT.toZ_ofNat,
      Q.mk_mul,map_mul,Q.mk_zero,map_zero] <;> ring

/-- The distance of two canonical nonnegative real-axis rational codes is
bounded by A/B whenever their k-th powers have distance at most A^k/B^k. -/
theorem inverse_power_distance (u v k A B : PTm n)
    (hu : Γ ⊢[PRAAx] canonical u) (hv : Γ ⊢[PRAAx] canonical v)
    (hpu : Γ ⊢[PRAAx] positive u) (hpv : Γ ⊢[PRAAx] positive v)
    (hk : Γ ⊢[PRAAx] le one k) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] distanceBounded (power u k) (power v k) (pw A k) (pw B k)) :
    Γ ⊢[PRAAx] distanceBounded u v A B := by
  let Du := denominatorOf (fstT u)
  let Dv := denominatorOf (fstT v)
  let D := Du*Dv
  let x := numerator (fstT u)*Dv
  let y := numerator (fstT v)*Du
  have hD : Γ ⊢[PRAAx] le one D := positive_product Du Dv
    (RationalValueBounds.denominator_positive _) (RationalValueBounds.denominator_positive _)
  have ru : Γ ⊢[PRAAx] represents u (radiusNumerator x) D := axis_rescale _ _ _ _ (axis_repr u hu hpu)
  have rv : Γ ⊢[PRAAx] represents v (radiusNumerator y) D :=
    represents_congr (.eqRefl _) (equal_refl _) (mul_comm _ _) (axis_rescale _ _ _ _ (axis_repr v hv hpv))
  refine (lt_or_le x y).orE ?_ ?_
  · exact distance_symmetric _ _ _ _ hB.wk (inverse_ordered v u y x D k A B hv.wk hu.wk
      hD.wk hk.wk hB.wk rv.wk ru.wk (le_of_lt Prf.hyp0)
      (distance_symmetric _ _ _ _ (pw_one_le hB.wk k) h.wk))
  · exact inverse_ordered u v x y D k A B hu.wk hv.wk hD.wk hk.wk hB.wk ru.wk rv.wk Prf.hyp0 h.wk

/-- The same estimate when the powered radius has unit numerator. -/
theorem inverse_unit_power_distance (u v k B : PTm n)
    (hu : Γ ⊢[PRAAx] canonical u) (hv : Γ ⊢[PRAAx] canonical v)
    (hpu : Γ ⊢[PRAAx] positive u) (hpv : Γ ⊢[PRAAx] positive v)
    (hk : Γ ⊢[PRAAx] le one k) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] distanceBounded (power u k) (power v k) one (pw B k)) :
    Γ ⊢[PRAAx] distanceBounded u v one B :=
  inverse_power_distance u v k one B hu hv hpu hpv hk hB
    (GaussianRationalDistanceOrder.distance_congr (.eqRefl _) (.eqRefl _)
      (AnalyticNumberTheory.Order.pw_one_base k).eqSymm (.eqRefl _) h)

end LeanProofs.IPRA.Analysis.GaussianNonnegativePowerDistance
