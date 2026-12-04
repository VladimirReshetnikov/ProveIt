import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootQuarterPhaseBound
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalSquareCancellation
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianDeterminantSignTransport

/-!
# The other fourth-power factors at the finite quarter-phase

For the actual finite scalar Taylor sum at a purely imaginary argument
of norm at most (15/16), the factors shifted by (1), (I), and (-I)
stay apart from zero. The proof uses their positive real references and
the same finite quadratic error as the first chord.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootQuarterFactors

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Probability.Variance (ad)
open CharacterRootQuarterPhaseBound (imaginaryArgument quarter_chord)
open GaussianArctangentCayleyValues (imaginaryCode imaginaryPoint)
open GaussianRationalHorner (canonical ofGaussian ofGaussian_canonical ofGaussian_represents
  positive_product qadd qadd_represents qmul qmul_canonical qmul_represents represents represents_rescale
  represents_congr canonical_unique)
open GaussianRationalMetric (bounded bounded_of_same_denominator qsub qnegative qnegative_represents
  qnegative_canonical)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation product_lower)
open GaussianRationalPolynomialExponential (scalarSum scalarBody)
open GaussianRationalReciprocal (bound_congr power powerF qone_represents_scaled)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr qsub_congr qadd_congr)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric)
open ComplexLogarithmRemainder (code scale oneCode normSq normSq_eval eval_re_code eval_im_code re im)
open GaussianRootAlgebra (equal equal_of_values equal_refl re_scale im_scale re_add im_add re_one im_one
  re_mul im_mul re_neg im_neg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private theorem one_le_sixteen : Γ ⊢[PRAAx] le one (num 16 : PTm n) :=
  le_of_eq_add (d := num 15) (by ipra_ring)

private theorem phase_within_one (a b : PTm n) (hcap : Γ ⊢[PRAAx] le (num 16*a) (num 15*b)) :
    Γ ⊢[PRAAx] le a b :=
  Common.mul_cancel_le one_le_sixteen
    (le_trans hcap (mul_le_mul_right b (le_of_eq_add (d := one) (by ipra_ring))))

private theorem shifted_reference_lower (a b c r : PTm n) (s : ZT n) (hb : Γ ⊢[PRAAx] le one b)
    (hc : Γ ⊢[PRAAx] represents c (code (ZT.ofNat r) s) one) :
    Γ ⊢[PRAAx] lower (qadd (qadd qone (imaginaryArgument a b)) c) one one := by
  let ar := scale a imaginaryCode
  let bc := scale b (code (ZT.ofNat r) s)
  let R := ComplexLogarithmRemainder.add (ComplexLogarithmRemainder.add (scale b oneCode) ar) bc
  let z := qadd (qadd qone (imaginaryArgument a b)) c
  have cRep := GaussianRationalSyntheticDivision.rescale_to c (code (ZT.ofNat r) s) one b b hc (by ipra_ring)
  have lhs := qadd_represents qone (imaginaryArgument a b) (scale b oneCode) ar b hb
    (qone_represents_scaled b) (ofGaussian_represents _ _ hb)
  have hR : Γ ⊢[PRAAx] represents z R b :=
    qadd_represents _ _ _ _ _ hb lhs cRep
  have hRe : ZT.toZ Γ (re R) = 𝔞(b*succ r) := by
    simp only [R, ar, bc, re_add, re_scale, re_one, imaginaryCode, eval_re_code, ZT.toZ_ofNat]
    ipra_simps
    ring
  let d := ad (im R).pos (im R).neg
  have hnorm : Γ ⊢[PRAAx] normSq R ≐ (b*succ r)*(b*succ r)+d*d := by
    have hi := sq_nat (Γ := Γ) (im R)
    rw [ZT.toZ_sq] at hi
    apply deriveNat
    rw [normSq_eval, hRe, hi]
    dsimp only [d]
    ipra_simps
    ring
  have hreal : Γ ⊢[PRAAx] le b (b*succ r) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left b (zero_lt_succ r))
  have hsq : Γ ⊢[PRAAx] le (b*b) (normSq R) :=
    le_trans (le_mul_mono hreal hreal) (le_congr (.eqRefl _) hnorm.eqSymm (le_add_right _ _))
  exact lower_from_representation z R b one one hb (le_refl one) hR
    (le_congr (by ipra_ring) (by ipra_ring) hsq)

theorem shifted_taylor_lower (a b K c r : PTm n) (s : ZT n) (hb : Γ ⊢[PRAAx] le one b)
    (hK : Γ ⊢[PRAAx] le one K) (hcap : Γ ⊢[PRAAx] le (num 16*a) (num 15*b))
    (hc : Γ ⊢[PRAAx] represents c (code (ZT.ofNat r) s) one) :
    Γ ⊢[PRAAx] lower (qadd (scalarSum (imaginaryArgument a b) K) c) one (num 16) := by
  let q := imaginaryArgument a b
  let X := qadd qone q
  let Y := scalarSum q K
  have hAB := phase_within_one a b hcap
  have hn : Γ ⊢[PRAAx] normSq (scale a imaginaryCode) ≐ a*a := by
    apply deriveNat
    simp only [normSq_eval, re_scale, im_scale, imaginaryCode, eval_re_code, eval_im_code, ZT.toZ_ofNat]
    ipra_simps
    ring
  have hq : Γ ⊢[PRAAx] bounded q a b := bounded_of_same_denominator hb
    (ofGaussian_represents _ _ hb) (le_congr hn.eqSymm (.eqRefl _) (le_refl _))
  have hBB := positive_product b b hb hb
  have hraw := GaussianExponentialLinearRemainder.original_finite_linear_remainder q a b K hb hAB hq
    (ofGaussian_canonical _ _ hb) hK
  have hrad : Γ ⊢[PRAAx] le ((a*a)*num 16) ((num 15*one)*(b*b)) :=
    le_congr (by ipra_ring) (by ipra_ring) (le_mul_mono hcap hAB)
  have herr := distance_radius_mono X Y (a*a) (b*b) (num 15*one) (num 16) hBB one_le_sixteen hrad
    (distance_symmetric _ _ _ _ hBB hraw)
  apply lower_congr (.eqRefl _) (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] succ (num 15)*one ≐ num 16)
  exact GaussianRationalWeightedApartness.lower_after_relative_error (qadd X c) (qadd Y c)
    one one (num 15) (le_refl one) (le_of_eq_add (d := num 14) (by ipra_ring))
    (shifted_reference_lower a b c r s hb hc)
    (bound_congr (GaussianNameArithmetic.sum_difference_cancel_right X Y c).eqSymm (.eqRefl _) (by ipra_ring) herr)

private theorem imaginary_square :
    Γ ⊢[PRAAx] qmul (imaginaryPoint : PTm n) imaginaryPoint ≐ qnegative qone := by
  let i : PTm n := imaginaryCode
  let j : PTm n := ComplexLogarithmRemainder.neg oneCode
  have he : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.mul i i) j := by
    apply equal_of_values <;>
      simp only [i,j,re_mul,im_mul,re_neg,im_neg,re_one,im_one,imaginaryCode,eval_re_code,eval_im_code,
        ZT.toZ_ofNat] <;> ipra_simps <;> ring
  have hi := ofGaussian_represents (Γ := Γ) i one (le_refl one)
  have hp := qmul_represents _ _ i i one one (le_refl one) (le_refl one) hi hi
  exact canonical_unique _ _ j one (qmul_canonical _ _) (qnegative_canonical _) (le_refl one)
    (represents_congr (.eqRefl _) he (by ipra_ring) hp)
    (qnegative_represents _ _ _ (ofGaussian_represents oneCode one (le_refl one)))

theorem fourth_power_eq (w : PTm n) (hw : Γ ⊢[PRAAx] canonical w) :
    Γ ⊢[PRAAx] power w (num 4) ≐ qmul (qmul w w) (qmul w w) := by
  have hs := GaussianRationalPowerAlgebra.power_two w hw
  exact (congrAp2 powerF (by ipra_ring : Γ ⊢[PRAAx] num 4 ≐ two*two) (.eqRefl _)).eqTrans
    ((GaussianRationalPowerAlgebra.power_composition w two two).eqSymm.eqTrans
      ((GaussianRationalPowerAlgebra.power_two _ (GaussianRationalReciprocal.power_canonical w two)).eqTrans
        (qmul_congr hs hs)))

/-- Exact factorization of the fourth-power chord. -/
theorem fourth_difference (w : PTm n) (hw : Γ ⊢[PRAAx] canonical w) :
    Γ ⊢[PRAAx] qsub (power w (num 4)) qone ≐
      qmul (qmul (qsub w qone) (qadd w qone))
        (qmul (qsub w imaginaryPoint) (qadd w imaginaryPoint)) := by
  let s := qmul w w
  have he := fourth_power_eq w hw
  have oneSq := GaussianReciprocalHorner.qmul_one_right (qone : PTm n) (qone_canonical (Γ := Γ))
  have f := (qsub_congr he oneSq.eqSymm).eqTrans (GaussianRationalSquareCancellation.difference_factorization s qone)
  have fl := (qsub_congr (.eqRefl s) oneSq.eqSymm).eqTrans (GaussianRationalSquareCancellation.difference_factorization w qone)
  have hnegative : Γ ⊢[PRAAx] qsub s (qnegative qone) ≐ qadd s qone :=
    qadd_congr (.eqRefl _) (GaussianDeterminantSignTransport.negative_involution _ qone_canonical)
  have fr := (hnegative.eqSymm.eqTrans (qsub_congr (.eqRefl _) imaginary_square.eqSymm)).eqTrans
    (GaussianRationalSquareCancellation.difference_factorization w imaginaryPoint)
  exact f.eqTrans (qmul_congr fl fr)

private theorem negative_imaginary_represents :
    Γ ⊢[PRAAx] represents (qnegative (imaginaryPoint : PTm n))
      (code (ZT.ofNat zero) (-ZT.ofNat one)) one := by
  have e : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.neg imaginaryCode)
      (code (ZT.ofNat zero) (-ZT.ofNat one)) := by
    apply equal_of_values <;>
      simp only [re_neg, im_neg, imaginaryCode, eval_re_code, eval_im_code, ZT.toZ_neg, ZT.toZ_ofNat] <;>
      try (ipra_simps; ring)
  exact represents_congr (.eqRefl _) e (.eqRefl _)
    (qnegative_represents _ _ _ (ofGaussian_represents imaginaryCode one (le_refl one)))

def separationFactor : PTm n := (num 16*num 16)*(num 16*num 16)

/-- A finite Taylor quarter-phase raised to the fourth power is separated
from one by at least (a/(65536b)). -/
theorem fourth_chord (a b K : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hK : Γ ⊢[PRAAx] le one K)
    (hcap : Γ ⊢[PRAAx] le (num 16*a) (num 15*b)) :
    Γ ⊢[PRAAx] lower (qsub (power (scalarSum (imaginaryArgument a b) K) (num 4)) qone)
      a (separationFactor*b) := by
  let w := scalarSum (imaginaryArgument a b) K
  have h16 := one_le_sixteen (Γ := Γ)
  have hD := positive_product (num 16) b h16 hb
  have e₁ := quarter_chord a b K hb hK hcap
  have e₂ := shifted_taylor_lower a b K qone one (ZT.ofNat zero) hb hK hcap
    (ofGaussian_represents oneCode one (le_refl one))
  have e₃ := shifted_taylor_lower a b K (qnegative imaginaryPoint) zero (-ZT.ofNat one) hb hK hcap
    negative_imaginary_represents
  have e₄ := shifted_taylor_lower a b K imaginaryPoint zero (ZT.ofNat one) hb hK hcap
    (ofGaussian_represents imaginaryCode one (le_refl one))
  have hleft := product_lower _ _ _ _ _ _ hD h16 e₁ e₂
  have hright := product_lower _ _ _ _ _ _ h16 h16 e₃ e₄
  have hprod := product_lower _ _ _ _ _ _ (positive_product _ _ hD h16)
    (positive_product _ _ h16 h16) hleft hright
  exact lower_congr (fourth_difference w (GaussianRationalFiniteSum.sum_canonical scalarBody _ _)).eqSymm
    (by ipra_ring) (by unfold separationFactor; ipra_ring) hprod

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootQuarterFactors
