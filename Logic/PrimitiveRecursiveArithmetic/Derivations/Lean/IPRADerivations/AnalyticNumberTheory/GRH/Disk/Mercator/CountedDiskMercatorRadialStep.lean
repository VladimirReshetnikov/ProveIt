import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorNormalization
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError

/-! # Exact radial-step algebra for a counted-disk affine factor -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorRadialStep

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul qzero canonical represents positive_product qadd_represents qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded qsub qnormSq qnormSq_represents)
open GaussianRationalSyntheticDivision (qone qone_canonical qadd_congr qsub_congr qmul_congr
  qzero_add qadd_sub_cancel)
open GaussianRationalReciprocal (reciprocal qone_represents_scaled)
open GaussianReciprocalHorner (qmul_one_right affine_inverse)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalLowerBounds (lower lower_from_representation lower_congr reciprocal_identity_of_lower)
open GaussianRationalReciprocal (bounded_product_one_right bound_congr)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalLinearProduct (qadd_zero_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalProductWitness (norm_multiply qnormSq_congr)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open ComplexLogarithmRemainder (normSq normSq_eval normSq_one oneCode scale re im eval_re_code eval_im_code)
open CountedDiskMercatorNormalization (affine)
open RationalArithmetic (add multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private theorem one_lower (D : PTm n) (hd : Γ ⊢[PRAAx] le one D) : Γ ⊢[PRAAx] lower qone D D :=
  lower_from_representation qone oneCode one D D (le_refl _) hd
    (GaussianRationalHorner.ofGaussian_represents _ _ (le_refl one))
    (le_congr (by ipra_ring) ((congrMul (.eqRefl _) normSq_one).eqTrans (by ipra_ring)).eqSymm (le_refl (D*D)))

/-- The entire affine path stays separated from zero by the same
strict partial radius that was used to pay the finite Mercator tail. -/
theorem affine_lower (s ξ D : PTm n) (hD : Γ ⊢[PRAAx] le two D)
    (hs : Γ ⊢[PRAAx] bounded s (pred D) D) (hξ : Γ ⊢[PRAAx] bounded ξ one one) :
    Γ ⊢[PRAAx] lower (affine s ξ) one D := by
  let w := qmul s ξ
  have hpos : Γ ⊢[PRAAx] le one D := le_trans (Common.one_le_succ _) hD
  have eq : Γ ⊢[PRAAx] one+pred D ≐ D :=
    ((add_comm _ _).eqTrans (succ_eq_add_one _).eqSymm).eqTrans (Common.pos_of_one_le hpos).eqSymm
  have predD : Γ ⊢[PRAAx] le one (pred D) := by
    apply le_of_add_le_add_right (c := one)
    exact le_congr (by ipra_ring) (eq.eqSymm.eqTrans (add_comm _ _)) hD
  have wBound : Γ ⊢[PRAAx] bounded w (pred D) D :=
    bound_congr (.eqRefl _) (Common.mul_one_right _) (.eqRefl _) (bounded_product_one_right hpos hs hξ)
  have away : Γ ⊢[PRAAx] distanceBounded (affine s ξ) qone (pred D) D :=
    bound_congr (qadd_sub_cancel qone w (qmul_canonical _ _)).eqSymm (.eqRefl _) (.eqRefl _) wBound
  exact GaussianRationalLowerWithError.lower_after_error qone (affine s ξ) one (pred D) D predD hpos
    (lower_congr (.eqRefl _) eq.eqSymm (.eqRefl _) (one_lower D hpos))
    (distance_symmetric _ _ _ _ hpos away)

def relativeStep (q h : PTm n) : PTm n := qmul (reciprocal q) h

/-- The normalized relative increment of the literal affine value.
This is a code identity for the exact reciprocal, before any log approximation. -/
theorem relative_identity (q h A B : PTm n) (hq : Γ ⊢[PRAAx] canonical q)
    (hh : Γ ⊢[PRAAx] canonical h) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hl : Γ ⊢[PRAAx] lower q A B) : Γ ⊢[PRAAx]
    qmul (qadd q h) (reciprocal q) ≐ qadd qone (relativeStep q h) := by
  have first : Γ ⊢[PRAAx] qadd (qadd (qmul qone q) h) qzero ≐ qadd q h :=
    (qadd_zero_right _ (GaussianRationalHorner.qadd_canonical _ _)).eqTrans
      (qadd_congr ((qmul_commutative qone q).eqTrans (qmul_one_right q hq)) (.eqRefl h))
  exact (qmul_congr first.eqSymm (.eqRefl _)).eqTrans
    ((affine_inverse qone q h qzero (reciprocal q) (reciprocal_identity_of_lower q A B hA hB hl)).eqTrans
      (qadd_congr (.eqRefl _) (qmul_congr (.eqRefl _) (qzero_add h hh))))

theorem relative_bound (q h C D A B : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hl : Γ ⊢[PRAAx] lower q A B) (hh : Γ ⊢[PRAAx] bounded h C D) : Γ ⊢[PRAAx]
    bounded (relativeStep q h) (B*C) (A*D) :=
  GaussianRationalReciprocal.bounded_product _ _ _ _ _ _ hA hD
    (GaussianRationalLowerBounds.inverse_bound q A B hA hB hl) hh

/-- Squared norms of consecutive affine values differ by the exact
multiplicative norm of their relative increment. -/
theorem relative_norm_square (q h A B : PTm n) (hq : Γ ⊢[PRAAx] canonical q)
    (hh : Γ ⊢[PRAAx] canonical h) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hl : Γ ⊢[PRAAx] lower q A B) : Γ ⊢[PRAAx]
    qnormSq (qadd q h) ≐ multiply (qnormSq q) (qnormSq (qadd qone (relativeStep q h))) := by
  let u := qadd qone (relativeStep q h)
  have same : Γ ⊢[PRAAx] qmul q u ≐ qadd q h :=
    (qmul_congr (.eqRefl _) (relative_identity q h A B hq hh hA hB hl).eqSymm).eqTrans
      ((GaussianReciprocalHorner.qmul_associative q (qadd q h) (reciprocal q)).eqSymm.eqTrans
        ((qmul_congr (qmul_commutative q (qadd q h)) (.eqRefl _)).eqTrans
          ((GaussianReciprocalHorner.qmul_associative _ _ _).eqTrans
            ((qmul_congr (.eqRefl _) (reciprocal_identity_of_lower q A B hA hB hl)).eqTrans
              (qmul_one_right _ (GaussianRationalHorner.qadd_canonical _ _))))))
  exact (qnormSq_congr same.eqSymm).eqTrans (norm_multiply q u)

/-- The exact squared norm of a near-one increment is its linear real
term plus an explicit squared-norm remainder. -/
theorem near_one_norm (u : PTm n) : Γ ⊢[PRAAx]
    qnormSq (qadd qone u) ≐ add (fraction one one)
      (add (multiply (fraction two one) (fstT u)) (qnormSq u)) := by
  let a := rawGaussian u
  let E := rawDen u
  let D := E*E
  have hE := raw_den_positive (Γ := Γ) u
  have hD := positive_product E E hE hE
  have oneP : Γ ⊢[PRAAx] le one (one : PTm n) := le_refl _
  have rep := raw_represents (Γ := Γ) u
  have lhs := qnormSq_represents _ _ E hE
    (qadd_represents qone u (scale E oneCode) a E hE (qone_represents_scaled E) rep)
  have real := RationalRepresentations.represents_multiply (Γ := Γ) _ _ _ _ _ _
    (fraction_represents two one oneP) rep.andE₁
  have rest := RationalRepresentations.represents_add (Γ := Γ) _ _ _ _ _ _
    real (qnormSq_represents u a E hE rep)
  have rhs := RationalRepresentations.represents_add (Γ := Γ) _ _ _ _ _ _
    (fraction_represents one one oneP) rest
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (GaussianRationalMetric.qnormSq_canonical _) (RationalArithmetic.add_guard _ _) lhs rhs hD
    (positive_product _ _ oneP (positive_product _ _ (positive_product _ _ oneP hE) hD))
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_add, ZT.toZ_ofNat, Q.mk_mul, map_mul, Q.mk_one, map_one]
  simp only [normSq_eval, GaussianRootAlgebra.re_add, GaussianRootAlgebra.im_add,
    GaussianRootAlgebra.re_scale, GaussianRootAlgebra.im_scale, oneCode, eval_re_code, eval_im_code,
    ZT.toZ_ofNat, Q.mk_one, Q.mk_zero, map_one, map_zero]
  ipra_simps
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorRadialStep
