import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalReciprocalLower
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedTaylorRightEdgeMargin

/-! # Rational factors on the normalized counted disk

At the original outer radius 15/8, the roots of radius 7/4 normalize to
at most 14/15, and the queries of radius 3/2 normalize to at most 4/5.
These margins bound the actual Blaschke denominator away from zero and
pay a factor two in the lower distance bound.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskRationalBlaschke

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalMetric (qsub bounded distanceBounded bounded_to_cleared bounded_of_cleared)
open GaussianRationalReciprocal
  (qone reciprocal normNumerator norm_conjugate bounded_product bounded_difference bound_congr qone_bounded)
open GaussianRationalLowerBounds (lower lower_congr norm_positive)
open GaussianRationalReciprocalLower (quotient_lower)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalConjugation (point point_represents)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel qone_canonical)
open GaussianRationalLinearProduct (qadd_commutative add_sub_right)
open GaussianCoefficientNameBounds (bounded_radius_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def denominator (a z : PTm n) : PTm n := qsub qone (qmul (point a) z)

def factor (a z : PTm n) : PTm n := qmul (qsub z a) (reciprocal (denominator a z))

ipra_subst denominator
ipra_subst factor

private theorem conjugate_bounded (a A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] bounded a A B) : Γ ⊢[PRAAx] bounded (point a) A B := by
  let E := rawDen a
  let x := rawGaussian a
  have hd := raw_den_positive (Γ := Γ) a
  have hrep := raw_represents (Γ := Γ) a
  exact bounded_of_cleared _ _ E A B hd hB (point_represents a x E hd hrep)
    (le_congr (congrMul (.eqRefl _) (norm_conjugate x).eqSymm) (.eqRefl _)
      (bounded_to_cleared _ x E A B hd hB hrep h))

/-- For the original counted-disk radii, the normalized denominator is
within three quarters of one and hence has norm at least one quarter. -/
theorem denominator_bounds (a z : PTm n)
    (ha : Γ ⊢[PRAAx] bounded a (num 14) (num 15))
    (hz : Γ ⊢[PRAAx] bounded z (num 4) (num 5)) :
    Γ ⊢[PRAAx] lower (denominator a z) one (num 4) ⋏ bounded (denominator a z) two one := by
  let p := qmul (point a) z
  let d := denominator a z
  have h15 : Γ ⊢[PRAAx] le one (num 15) := Common.one_le_succ (num 14)
  have h5 : Γ ⊢[PRAAx] le one (num 5) := Common.one_le_succ (num 4)
  have h4 : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ (num 3)
  have hp := bounded_product (point a) z (num 14) (num 15) (num 4) (num 5)
    h15 h5 (conjugate_bounded a _ _ h15 ha) hz
  have h3 : Γ ⊢[PRAAx] bounded p (num 3) (num 4) :=
    bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ h15 h5) h4
      (le_of_eq_add (d := one) (by ipra_ring)) hp
  have cancel : Γ ⊢[PRAAx] qsub qone d ≐ p := by
    have sum := (qadd_commutative (Γ := Γ) d p).eqTrans (add_sub_right p qone qone_canonical)
    exact (qsub_congr sum.eqSymm (.eqRefl _)).eqTrans (qadd_sub_cancel d p (qmul_canonical _ _))
  have near : Γ ⊢[PRAAx] distanceBounded qone d (num 3) (num 4) :=
    bound_congr cancel.eqSymm (.eqRefl _) (.eqRefl _) h3
  have positive := RetainedTaylorRightEdgeMargin.lower_of_near_unit d
    (GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ h4 near)
  have cap : Γ ⊢[PRAAx] bounded d two one :=
    bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ (le_refl one) h4) (le_refl one)
      (le_of_eq_add (d := one) (by ipra_ring))
      (bounded_difference qone p one one (num 3) (num 4) (le_refl one) h4 qone_bounded h3)
  exact .andI positive cap

/-- The exact normalized factor loses at most two in the lower distance
bound to its root on the original counted disk. -/
theorem factor_lower (a z A B : PTm n)
    (ha : Γ ⊢[PRAAx] bounded a (num 14) (num 15))
    (hz : Γ ⊢[PRAAx] bounded z (num 4) (num 5))
    (hB : Γ ⊢[PRAAx] le one B)
    (hdist : Γ ⊢[PRAAx] lower (qsub z a) A B) :
    Γ ⊢[PRAAx] lower (factor a z) A (two*B) := by
  have h := denominator_bounds a z ha hz
  have hn : Γ ⊢[PRAAx] le one (normNumerator (denominator a z)) :=
    norm_positive _ one (num 4) (le_refl one) (Common.one_le_succ (num 3)) h.andE₁
  exact lower_congr (.eqRefl _) (by ipra_ring) (mul_comm _ _)
    (quotient_lower _ _ A B two one hB Common.one_le_two (le_refl one) hn hdist h.andE₂)

theorem factor_lower_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (bounded (var 0) (num 14) (num 15) ⟶ bounded (var 1) (num 4) (num 5) ⟶
      le one (var 3) ⟶ lower (qsub (var 1) (var 0)) (var 2) (var 3) ⟶
      lower (factor (var 0) (var 1)) (var 2) (two*var 3)) :=
  closeUniv 4 (.impI (.impI (.impI (.impI (factor_lower _ _ _ _
    hyp2.wk hyp2 Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskRationalBlaschke
