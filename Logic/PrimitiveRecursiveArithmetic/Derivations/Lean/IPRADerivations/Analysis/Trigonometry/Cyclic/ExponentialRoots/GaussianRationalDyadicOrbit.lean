import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.GaussianDyadicOrbitIndices
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.GaussianRationalOrbitMoments
import IPRADerivations.Analysis.Names.Arithmetic.GaussianBoundedInverseApartness
import IPRADerivations.Analysis.Geometry.HalfAngles.GaussianRationalHalfAngleRecovery
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianDeterminantSignTransport
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalRelativeTwoTerm

/-! # A rational rotation with uniformly small dyadic circle moments -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalDyadicOrbit

open_ipra
open GaussianRationalHorner (canonical qmul ofGaussian_represents)
open GaussianRationalMetric (bounded distanceBounded qnormSq qsub qnegative qnegative_canonical
  qnegative_represents qsub_represents)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr)
open GaussianRationalReciprocal (power powerF power_succ bound_congr)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalMatrixFiniteSums (minusOne negative_as_minusOne)
open GaussianRationalPowerAlgebra (norm_one unit_power unit_bounded power_two power_composition)
open GaussianRationalPowerDifference (unit_disk_power_difference)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalOrbitMoments (powerSum power_sum_bound_at_power)
open GaussianDyadicOrbitIndices (stride stride_le stride_product oddPart cofactor_le cofactor_odd)
open GaussianRationalHalfAngleIteration (iterate iterate_unit iterate_canonical)
open GaussianBalancedRadiusSyntax (unit unit_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open ComplexLogarithmRemainder (normSq normSq_neg normSq_one normSq_scale oneCode scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem negative_one_unit : Γ ⊢[PRAAx] qnormSq (minusOne : PTm n) ≐ fraction one one :=
  (GaussianRationalRelativeTwoTerm.norm_negative qone).eqTrans norm_one

private theorem negative_one_square : Γ ⊢[PRAAx] qmul (minusOne : PTm n) minusOne ≐ qone :=
  (negative_as_minusOne minusOne).eqSymm.eqTrans
    (GaussianDeterminantSignTransport.negative_involution qone qone_canonical)

private theorem negative_one_even (b : PTm n) : Γ ⊢[PRAAx] power minusOne (two*b) ≐ qone := by
  have squared := (power_two (Γ := Γ) minusOne (qnegative_canonical qone)).eqTrans negative_one_square
  exact (power_composition minusOne two b).eqSymm.eqTrans
    ((congrAp2 powerF (.eqRefl b) squared).eqTrans (GaussianRationalRoundedPower.qone_power b))

private theorem negative_one_odd (b : PTm n) (hb : Γ ⊢[PRAAx] rem b two ≐ one) :
    Γ ⊢[PRAAx] power minusOne b ≐ minusOne := by
  have e : Γ ⊢[PRAAx] b ≐ succ (two*quo b two) :=
    (div_mod b one).andE₁.eqTrans ((congrAdd (.eqRefl _) hb).eqTrans (by ipra_ring))
  exact (congrAp2 powerF e (.eqRefl minusOne)).eqTrans
    ((power_succ minusOne _).eqTrans
      ((qmul_congr (negative_one_even (quo b two)) (.eqRefl minusOne)).eqTrans
        ((GaussianRationalPowerAlgebra.qmul_commutative qone minusOne).eqTrans
          (GaussianReciprocalHorner.qmul_one_right minusOne (qnegative_canonical qone)))))

private theorem negative_one_chord : Γ ⊢[PRAAx] lower (qsub (minusOne : PTm n) qone) one one := by
  let a : PTm n := ComplexLogarithmRemainder.neg oneCode
  let c := scale two a
  have oneRep := ofGaussian_represents (Γ := Γ) (oneCode : PTm n) one (le_refl _)
  have chordRep := qsub_represents minusOne qone a oneCode one (le_refl _)
    (qnegative_represents qone oneCode one oneRep) oneRep
  have coordinates : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (GaussianRootAlgebra.sub a oneCode) c := by
    apply GaussianRootAlgebra.equal_of_values <;>
      simp only [a, c, GaussianRootAlgebra.re_sub, GaussianRootAlgebra.im_sub,
        GaussianRootAlgebra.re_scale, GaussianRootAlgebra.im_scale,
        GaussianRootAlgebra.re_neg, GaussianRootAlgebra.im_neg] <;> ipra_simps <;> ring
  have norm : Γ ⊢[PRAAx] normSq c ≐ two*two :=
    (normSq_scale two a).eqTrans ((congrMul (.eqRefl _) (normSq_neg oneCode |>.eqTrans normSq_one)).eqTrans
      (Common.mul_one_right _))
  have small : Γ ⊢[PRAAx] le (one*one*(one*one)) (one*one*normSq c) :=
    le_congr (by ipra_ring) ((congrMul (.eqRefl (one*one)) norm).eqTrans (by ipra_ring)).eqSymm
      (le_mul_mono (Γ := Γ) Common.one_le_two Common.one_le_two)
  exact lower_from_representation _ c one one one (le_refl one) (le_refl one)
    (GaussianRationalHorner.represents_congr (.eqRefl _) coordinates (.eqRefl _) chordRep) small

def grid (T : PTm n) : PTm n := num 400*unit T*unit T
def rotation (k T : PTm n) : PTm n := iterate minusOne (grid T) k

ipra_subst grid
ipra_subst rotation

private theorem grid_positive (T : PTm n) : Γ ⊢[PRAAx] le one (grid T) :=
  GaussianRationalHorner.positive_product _ _ (GaussianRationalHorner.positive_product _ _
    (Common.one_le_succ (num 399)) (unit_positive _)) (unit_positive _)

theorem rotation_unit (k T : PTm n) : Γ ⊢[PRAAx] qnormSq (rotation k T) ≐ fraction one one :=
  iterate_unit minusOne (grid T) k (grid_positive T) negative_one_unit

private theorem half_turn (k T : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (power (rotation k T) (unit k)) minusOne (unit k) (unit T) := by
  have h := GaussianRationalHalfAngleRecovery.actual_recovery (Γ := Γ) minusOne (grid T) T k
    (grid_positive T) (qnegative_canonical qone) negative_one_unit (le_refl _)
  exact distance_radius_mono_same (unit_positive T)
    (le_of_lt (Common.pred_lt (Common.pos_of_one_le (unit_positive k)))) h

private theorem power_binding (z a b c d : PTm n) (h : Γ ⊢[PRAAx] a*b ≐ c*d) :
    Γ ⊢[PRAAx] power (power z a) b ≐ power (power z c) d :=
  (power_composition z a b).eqTrans
    ((congrAp2 powerF h (.eqRefl z)).eqTrans (power_composition z c d).eqSymm)

/-- At every positive degree below the full sample count the actual
dyadic rotation sum has an explicit bound tending to zero with precision. -/
theorem degree_sum (k T j : PTm n) (hj : Γ ⊢[PRAAx] le one j)
    (hjm : Γ ⊢[PRAAx] lt j (unit (succ k)))
    (hf : Γ ⊢[PRAAx] le (num 4*unit k*unit k) (unit T)) :
    Γ ⊢[PRAAx] bounded (powerSum (power (rotation k T) j) (unit (succ k)))
      (num 8*unit k*unit k*unit k) (unit T) := by
  let z := rotation k T
  let M := unit k
  let m := unit (succ k)
  let F := unit T
  let w := power z j
  let l := stride k j
  let b := oddPart j
  let u := power z M
  have hj' : Γ ⊢[PRAAx] le j (two*M) :=
    le_congr (.eqRefl j) (GaussianDyadicOrbitIndices.size k) (le_of_lt hjm)
  have unitZ := rotation_unit (Γ := Γ) k T
  have unitW := unit_power z j unitZ
  have hu := unit_bounded u (unit_power z M unitZ)
  have hn : Γ ⊢[PRAAx] bounded (minusOne : PTm n) one one :=
    unit_bounded _ negative_one_unit
  have close := half_turn (Γ := Γ) k T
  have powered (i : PTm n) : Γ ⊢[PRAAx] distanceBounded (power u i) (power minusOne i) (i*M) F :=
    unit_disk_power_difference _ _ _ _ _ (unit_positive T) hu hn close
  have lRead : Γ ⊢[PRAAx] power w l ≐ power u b := power_binding z j l M b (stride_product k j hj hjm)
  have near : Γ ⊢[PRAAx] distanceBounded (power w l) minusOne (b*M) F :=
    distance_congr lRead.eqSymm (negative_one_odd b (cofactor_odd j hj)) (.eqRefl _) (.eqRefl _) (powered b)
  have translate : Γ ⊢[PRAAx] distanceBounded (qsub (power w l) qone) (qsub minusOne qone) (b*M) F :=
    bound_congr (GaussianNameArithmetic.sum_difference_cancel_right (power w l) minusOne (qnegative qone)).eqSymm
      (.eqRefl _) (.eqRefl _) near
  have hb : Γ ⊢[PRAAx] le b (two*M) := le_trans (cofactor_le j) hj'
  have pay : Γ ⊢[PRAAx] le ((two*one)*(b*M)) (one*F) :=
    le_congr (by ipra_ring) (one_mul F).eqSymm
      (le_trans (mul_le_mul_left two (mul_le_mul_right M hb)) (le_congr (by ipra_ring) (.eqRefl _) hf))
  have apart : Γ ⊢[PRAAx] lower (qsub (power w l) qone) one two :=
    lower_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right _)
      (GaussianBoundedInverseApartness.lower_under_half_error _ _ _ _ _ _
        (le_refl one) (unit_positive T) negative_one_chord translate pay)
  have mRead : Γ ⊢[PRAAx] power w m ≐ power u (two*j) := power_binding z j m M (two*j)
    ((congrMul (.eqRefl j) (GaussianDyadicOrbitIndices.size k)).eqTrans (by dsimp only [M, unit]; ipra_ring))
  have wrap : Γ ⊢[PRAAx] bounded (qsub (power w m) qone) (two*j*M) F :=
    distance_congr mRead.eqSymm (negative_one_even j) (.eqRefl _) (.eqRefl _) (powered (two*j))
  have total := power_sum_bound_at_power w m l (two*j*M) F two unitW
    (unit_positive T) Common.one_le_two apart wrap
  have cap : Γ ⊢[PRAAx] le (l*(two*j*M)*two) (num 8*M*M*M) :=
    le_congr (.eqRefl _) (by dsimp only [M, unit]; ipra_ring)
      (mul_le_mul_right two (le_mul_mono (stride_le k j) (mul_le_mul_right M (mul_le_mul_left two hj'))))
  exact GaussianCoefficientNameBounds.bounded_radius_mono_same (unit_positive T) cap total

end LeanProofs.IPRA.Analysis.GaussianRationalDyadicOrbit
