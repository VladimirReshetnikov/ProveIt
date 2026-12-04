import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds

/-! # Cleared Poisson bounds on the counted disk -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonArithmetic

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq normSq_eval scale)
open GaussianRootAlgebra (sub re_sub im_sub re_scale im_scale)
open GaussianRationalHorner (represents represents_rescale positive_product)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (qnormSq bounded qnormSq_represents
  comparison_to_cleared comparison_of_cleared bounded_to_cleared)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open RationalArgmin (rationalLE rationalLE_congr reflexive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem squared_identity (u v : PTm n) : Γ ⊢[PRAAx]
    num 42*normSq (sub u v)+num 7*normSq v ≐
      num 6*normSq u+normSq (sub (scale (num 7) v) (scale (num 6) u)) := by
  apply deriveNat
  ipra_simps
  simp only [normSq_eval, re_sub, im_sub, re_scale, im_scale]
  ipra_simps
  ring

/-- Clear a common denominator E after multiplying both circle
coordinates by 15. The boundary radius is 14 and the query radius
is at most 12. The actual Poisson denominator has a positive gap. -/
theorem denominator_lower (u v E : PTm n)
    (hu : Γ ⊢[PRAAx] normSq u ≐ num 196*(E*E))
    (hv : Γ ⊢[PRAAx] le (normSq v) (num 144*(E*E))) :
    Γ ⊢[PRAAx] le (num 4*(E*E)) (normSq (sub u v)) := by
  let D := normSq (sub u v)
  let U := normSq u
  let V := normSq v
  let t := normSq (sub (scale (num 7) v) (scale (num 6) u))
  have base : Γ ⊢[PRAAx] le (num 42*(num 4*(E*E))+num 7*V) (num 6*U) :=
    le_congr (.eqRefl _)
      ((show Γ ⊢[PRAAx] num 42*(num 4*(E*E))+num 7*(num 144*(E*E)) ≐ num 6*(num 196*(E*E))
          by ipra_ring).eqTrans (congrMul (.eqRefl _) hu.eqSymm))
      (Common.add_le_add (le_refl _) (mul_le_mul_left (num 7) hv))
  have compare : Γ ⊢[PRAAx] le (num 42*(num 4*(E*E))+num 7*V) (num 42*D+num 7*V) :=
    le_trans base
      (le_congr (.eqRefl _) (squared_identity u v).eqSymm (le_add_right (num 6*U) t))
  exact RationalValueBounds.positive_cancel (Common.one_le_succ (num 41))
    (le_of_add_le_add_right compare)

/-- The original Harnack constant 13 bounds the cleared Poisson
numerator by 13 times its actual denominator. -/
theorem numerator_le_thirteen (u v E : PTm n)
    (hu : Γ ⊢[PRAAx] normSq u ≐ num 196*(E*E))
    (hv : Γ ⊢[PRAAx] le (normSq v) (num 144*(E*E))) :
    Γ ⊢[PRAAx] le (normSq u) (normSq v+num 13*normSq (sub u v)) := by
  let D := normSq (sub u v)
  let U := normSq u
  let V := normSq v
  let t := normSq (sub (scale (num 7) v) (scale (num 6) u))
  have base : Γ ⊢[PRAAx] le (num 42*U+num 49*V) (num 78*U) := by
    have read : Γ ⊢[PRAAx] num 42*U+num 49*(num 144*(E*E)) ≐ num 78*U :=
      (congrAdd (congrMul (.eqRefl _) hu) (.eqRefl _)).eqTrans
        ((show Γ ⊢[PRAAx] num 42*(num 196*(E*E))+num 49*(num 144*(E*E)) ≐ num 78*(num 196*(E*E))
            by ipra_ring).eqTrans (congrMul (.eqRefl _) hu.eqSymm))
    exact le_congr (.eqRefl _) read (Common.add_le_add (le_refl _) (mul_le_mul_left (num 49) hv))
  have read : Γ ⊢[PRAAx] num 42*(V+num 13*D)+num 49*V ≐ num 78*U+num 13*t :=
    (show Γ ⊢[PRAAx] num 42*(V+num 13*D)+num 49*V ≐ num 13*(num 42*D+num 7*V)
      by ipra_ring).eqTrans ((congrMul (.eqRefl _) (squared_identity u v)).eqTrans (by ipra_ring))
  have compare : Γ ⊢[PRAAx] le (num 42*U+num 49*V) (num 42*(V+num 13*D)+num 49*V) :=
    le_trans base (le_congr (.eqRefl _) read.eqSymm (le_add_right (num 78*U) (num 13*t)))
  exact RationalValueBounds.positive_cancel (Common.one_le_succ (num 41))
    (le_of_add_le_add_right compare)

def circleNumerator (u v : PTm n) : PTm n := scale (rawDen v) (rawGaussian u)
def queryNumerator (u v : PTm n) : PTm n := scale (rawDen u) (rawGaussian v)
def kernelDenominator (u v : PTm n) : PTm n := normSq (sub (circleNumerator u v) (queryNumerator u v))
def kernelNumerator (u v : PTm n) : PTm n := monus (normSq (circleNumerator u v)) (normSq (queryNumerator u v))
def kernel (u v : PTm n) : PTm n := fraction (kernelNumerator u v) (kernelDenominator u v)

/-- The radius hypotheses at the common denominator of the original points. -/
theorem cleared_radii (u v : PTm n)
    (hu : Γ ⊢[PRAAx] qnormSq u ≐ fraction (num 196) one)
    (hv : Γ ⊢[PRAAx] bounded v (num 12) one) :
    Γ ⊢[PRAAx] normSq (circleNumerator u v) ≐ num 196*((rawDen u*rawDen v)*(rawDen u*rawDen v)) ⋏
      le (normSq (queryNumerator u v)) (num 144*((rawDen u*rawDen v)*(rawDen u*rawDen v))) := by
  let E := rawDen u*rawDen v
  let U := circleNumerator u v
  let V := queryNumerator u v
  have hE : Γ ⊢[PRAAx] le one E :=
    positive_product _ _ (raw_den_positive u) (raw_den_positive v)
  have repU : Γ ⊢[PRAAx] represents u U E := represents_rescale _ _ _ _ (raw_represents u)
  have repV : Γ ⊢[PRAAx] represents v V E :=
    GaussianRationalSyntheticDivision.rescale_to _ _ _ _ _ (raw_represents v) (mul_comm _ _)
  have squared := qnormSq_represents u U E hE repU
  have oneE : Γ ⊢[PRAAx] le one (E*E) := positive_product _ _ hE hE
  have target := fraction_represents (Γ := Γ) (num 196) one (le_refl one)
  have leU : Γ ⊢[PRAAx] le (normSq U) (num 196*(E*E)) :=
    le_congr (one_mul (normSq U)) (.eqRefl _)
      (comparison_to_cleared _ _ (normSq U) (num 196) (E*E) one squared target
        (rationalLE_congr hu.eqSymm (.eqRefl _) (reflexive _)))
  have geU : Γ ⊢[PRAAx] le (num 196*(E*E)) (normSq U) :=
    le_congr (mul_comm (E*E) (num 196)) (Common.mul_one_right _)
      (comparison_to_cleared _ _ (num 196) (normSq U) one (E*E) target squared
        (rationalLE_congr (.eqRefl _) hu.eqSymm (reflexive _)))
  have hU : Γ ⊢[PRAAx] normSq U ≐ num 196*(E*E) := le_antisymm leU geU
  have hV : Γ ⊢[PRAAx] le (normSq V) (num 144*(E*E)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (bounded_to_cleared v V E (num 12) one hE (le_refl one) repV hv)
  exact .andI hU hV

/-- On the actual rational radius-14 circle and for a radius-12
query the computed Poisson denominator is positive and the coefficient
is at most 13. Both input points use their original rational codes. -/
theorem rational_kernel_bounds (u v : PTm n)
    (hu : Γ ⊢[PRAAx] qnormSq u ≐ fraction (num 196) one)
    (hv : Γ ⊢[PRAAx] bounded v (num 12) one) :
    Γ ⊢[PRAAx] le one (kernelDenominator u v) ⋏ rationalLE (kernel u v) (fraction (num 13) one) := by
  let E := rawDen u*rawDen v
  let U := circleNumerator u v
  let V := queryNumerator u v
  let D := kernelDenominator u v
  let A := kernelNumerator u v
  have hE : Γ ⊢[PRAAx] le one E :=
    positive_product _ _ (raw_den_positive u) (raw_den_positive v)
  have oneE : Γ ⊢[PRAAx] le one (E*E) := positive_product _ _ hE hE
  have hU : Γ ⊢[PRAAx] normSq U ≐ num 196*(E*E) := (cleared_radii u v hu hv).andE₁
  have hV : Γ ⊢[PRAAx] le (normSq V) (num 144*(E*E)) := (cleared_radii u v hu hv).andE₂
  have hD : Γ ⊢[PRAAx] le one D := le_trans
    (positive_product _ _ (Common.one_le_succ (num 3)) oneE) (denominator_lower U V E hU hV)
  have cap : Γ ⊢[PRAAx] le (normSq U) (normSq V+num 13*D) := numerator_le_thirteen U V E hU hV
  have hA : Γ ⊢[PRAAx] le A (num 13*D) := by
    refine .orE (lt_or_le (normSq U) (normSq V)) ?_ ?_
    · have zeroed : (lt (normSq U) (normSq V) :: Γ) ⊢[PRAAx] A ≐ zero :=
        (le_of_lt Prf.hyp0 : (lt (normSq U) (normSq V) :: Γ) ⊢[PRAAx] le (normSq U) (normSq V))
      exact le_congr zeroed.eqSymm (.eqRefl _) (zero_le _)
    · let Δ := le (normSq V) (normSq U) :: Γ
      have e : Δ ⊢[PRAAx] normSq U ≐ normSq V+A := eq_add_of_le Prf.hyp0
      exact le_of_add_le_add_right
        (le_congr (e.eqTrans (add_comm _ _)) (add_comm _ _) cap.wk)
  exact .andI hD (comparison_of_cleared _ _ A (num 13) D one hD (le_refl one)
    (fraction_represents _ _ hD) (fraction_represents _ _ (le_refl one))
    (le_congr (one_mul A).eqSymm (.eqRefl _) hA))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonArithmetic
