import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorSlope
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorRadialStep
import IPRADerivations.Analysis.Polynomials.Taylor.GaussianRational.GaussianRationalUniformFirstOrderPolynomial

/-! # Uniform first-order comparison on the literal finite Mercator path -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorCell

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical qadd qmul positive_product)
open GaussianRationalSyntheticDivision (qone qsub_congr)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalLowerBounds (lower)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_scale distance_triangle_same)
open GaussianRationalFirstOrderPolynomial (slope)
open GaussianRationalUniformFirstOrderPolynomial (constant)
open GaussianFiniteLogarithmPolynomial (polynomial value polynomial_length polynomial_evaluation)
open GaussianBalancedRadiusSyntax (unit unit_positive)
open CountedDiskMercatorPolynomial (terms)
open CountedDiskMercatorRadialStep (relativeStep)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem half_after_blocks (D s : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le (unit s*pw (pred D) (D*s)) (pw D (D*s)) := by
  let R := pred D
  have width := Common.pos_of_one_le hD
  have step := le_congr (congrMul (.eqRefl _) (congrAp2 powF width.eqSymm (.eqRefl _)))
    (congrAp2 powF width.eqSymm width.eqSymm) (pw_bernoulli_half (Γ := Γ) R)
  exact le_congr ((pw_mul_bases two (pw R D) s).eqTrans
    (congrMul (.eqRefl _) (pw_pow R D s))) (pw_pow D D s) (pw_le_pw s step)

/-- This is the original cutoff program, run with enough dyadic precision
to absorb the reciprocal constant as well as the geometric tail. -/
def degree (D k : PTm n) : PTm n := terms D (D+k)
ipra_subst degree

theorem degree_positive (D k : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (degree D k) :=
  positive_product _ _ hD (unit_positive (D+k))

theorem cutoff_pays_slope (D k : PTm n) (hD : Γ ⊢[PRAAx] le one D) : Γ ⊢[PRAAx]
    le ((D*pw (pred D) (degree D k))*unit k) (pw D (degree D k)) := by
  let s := unit (D+k)
  let P := pw (pred D) (degree D k)
  have small (j : PTm n) : Γ ⊢[PRAAx] le j (unit j) :=
    le_trans (le_succ_self _) (RationalClosure.succ_le_two_pow j)
  have payment : Γ ⊢[PRAAx] le (D*unit k) (unit (D+k)) :=
    le_congr (.eqRefl _) (pw_add two D k).eqSymm (mul_le_mul_right (unit k) (small D))
  have grow : Γ ⊢[PRAAx] le (unit (D+k)) (unit s) :=
    pw_le_pw_exp (Common.one_le_succ one) (small (D+k))
  exact le_trans (le_congr (show Γ ⊢[PRAAx] (D*unit k)*P ≐ (D*P)*unit k by ipra_ring)
    (.eqRefl _) (mul_le_mul_right P (le_trans payment grow))) (half_after_blocks D s hD)

theorem paid_slope (D k w : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hw : Γ ⊢[PRAAx] canonical w) (ha : Γ ⊢[PRAAx] lower (qadd qone w) one D)
    (hb : Γ ⊢[PRAAx] bounded w (pred D) D) : Γ ⊢[PRAAx]
    distanceBounded (slope (polynomial (degree D k)) w (degree D k))
      (reciprocal (qadd qone w)) one (unit k) :=
  distance_radius_mono _ _ _ _ _ _ (pw_one_le hD _) (unit_positive _)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (cutoff_pays_slope D k hD))
    (CountedDiskMercatorSlope.slope_reciprocal_error _ w D (degree_positive D k hD) hw hD ha hb)

def quadraticConstant (D k : PTm n) : PTm n :=
  constant (polynomial (degree D k)) (degree D k) one
ipra_subst quadraticConstant

/-- The increment of the original finite Mercator sum agrees with the actual
relative step up to a uniform quadratic mesh error and the paid slope tail. -/
theorem mercator_increment (D k w h A B : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hw : Γ ⊢[PRAAx] canonical w) (ha : Γ ⊢[PRAAx] lower (qadd qone w) one D)
    (hb : Γ ⊢[PRAAx] bounded w (pred D) D) (ht : Γ ⊢[PRAAx] bounded w one one)
    (hx : Γ ⊢[PRAAx] bounded (qadd w h) one one) (hh : Γ ⊢[PRAAx] bounded h A B) :
    Γ ⊢[PRAAx] distanceBounded
      (qsub (value (degree D k) (qadd w h)) (value (degree D k) w))
      (relativeStep (qadd qone w) h)
      (quadraticConstant D k*A*A*unit k+A*B) (B*B*unit k) := by
  let d := degree D k
  let C := polynomial d
  let K := quadraticConstant D k
  let J := unit k
  let r := reciprocal (qadd qone w)
  let s := slope C w d
  let increment := qsub (value d (qadd w h)) (value d w)
  have hJ := unit_positive (Γ := Γ) k
  have hBB := positive_product _ _ hB hB
  have hBJ := positive_product _ _ hB hJ
  have hBBJ := positive_product _ _ hBB hJ
  have Taylor : Γ ⊢[PRAAx] distanceBounded increment (qmul h s) (K*A*A) (B*B) :=
    distance_congr (qsub_congr (polynomial_evaluation d _) (polynomial_evaluation d _)) (.eqRefl _)
      (.eqRefl _) (.eqRefl _)
      (GaussianRationalUniformFirstOrderPolynomial.first_order_bound C w h d one A B
        (polynomial_length d) (le_refl _) ht hx hB hh)
  have linear : Γ ⊢[PRAAx] distanceBounded (qmul h s) (relativeStep (qadd qone w) h) A (B*J) :=
    distance_congr (.eqRefl _) (GaussianRationalPowerAlgebra.qmul_commutative h r) (Common.mul_one_right _) (.eqRefl _)
      (GaussianRationalRoundedPower.distance_mul_left hB hJ hh (paid_slope D k w hD hw ha hb))
  have retimed : Γ ⊢[PRAAx] distanceBounded (qmul h s) (relativeStep (qadd qone w) h) (A*B) (B*B*J) :=
    distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (show Γ ⊢[PRAAx] (B*J)*B ≐ B*B*J by ipra_ring)
      (distance_radius_scale hBJ hB linear)
  exact distance_triangle_same _ _ _ _ _ _ hBBJ (distance_radius_scale hBB hJ Taylor) retimed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorCell
