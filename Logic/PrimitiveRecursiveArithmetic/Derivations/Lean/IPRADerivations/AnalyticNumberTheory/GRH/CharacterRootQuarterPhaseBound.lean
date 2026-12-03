import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalWeightedApartness
import IPRADerivations.Analysis.Exponential.Estimates.GaussianExponentialLinearRemainder
import IPRADerivations.Analysis.Trigonometry.Arctangent.Cayley.Coordinates.GaussianArctangentCayleyValues

/-!
# Separation of a finite exponential at the small imaginary phase

For an argument of norm at most (k/(k+1)), the quadratic Taylor error
leaves at least (1/(k+1)) of the linear term's norm. In particular the
quarter phase of a reciprocal root branch lies inside the (15/16) cap
once the literal Machin observation is bounded by (15/4).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootQuarterPhaseBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianArctangentCayleyValues (imaginaryCode)
open GaussianRationalHorner (ofGaussian ofGaussian_canonical ofGaussian_represents canonical qadd positive_product)
open GaussianRationalLowerBounds (lower lower_from_representation)
open GaussianRationalMetric (bounded bounded_of_same_denominator distanceBounded qsub qnegative)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalSyntheticDivision (qone qsub_congr qadd_sub_cancel)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric)
open GaussianRationalReciprocal (bound_congr)
open ComplexLogarithmRemainder (scale normSq normSq_eval eval_re_code eval_im_code)
open GaussianRootAlgebra (re_scale im_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The quadratic remainder turned into an actual quantitative chord bound. -/
theorem finite_chord (q A B K k : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hk : Γ ⊢[PRAAx] le one k)
    (hK : Γ ⊢[PRAAx] le one K) (hcap : Γ ⊢[PRAAx] le (succ k*A) (k*B))
    (hc : Γ ⊢[PRAAx] canonical q) (hq : Γ ⊢[PRAAx] bounded q A B)
    (hl : Γ ⊢[PRAAx] lower q A B) :
    Γ ⊢[PRAAx] lower (qsub (scalarSum q K) qone) A (succ k*B) := by
  let X := qadd qone q
  let Y := scalarSum q K
  let H := succ k*B
  have hk' : Γ ⊢[PRAAx] le one (succ k) := zero_lt_succ k
  have hH := positive_product (succ k) B hk' hB
  have hBB := positive_product B B hB hB
  have hAB : Γ ⊢[PRAAx] le A B :=
    Common.mul_cancel_le hk' (le_trans hcap (mul_le_mul_right B (le_succ_self k)))
  have hrad : Γ ⊢[PRAAx] le ((A*A)*H) ((k*A)*(B*B)) :=
    le_congr (by unfold H; ipra_ring) (by ipra_ring) (mul_le_mul_right (A*B) hcap)
  have raw := GaussianExponentialLinearRemainder.original_finite_linear_remainder q A B K hB hAB hq hc hK
  have hXY : Γ ⊢[PRAAx] distanceBounded X Y (k*A) H :=
    distance_radius_mono X Y (A*A) (B*B) (k*A) H hBB hH hrad
      (distance_symmetric _ _ _ _ hBB raw)
  have e : Γ ⊢[PRAAx] qsub q (qsub Y qone) ≐ qsub X Y :=
    (qsub_congr (qadd_sub_cancel qone q hc).eqSymm (.eqRefl _)).eqTrans
      (GaussianNameArithmetic.sum_difference_cancel_right X Y (qnegative qone))
  exact GaussianRationalWeightedApartness.lower_after_relative_error q (qsub Y qone) A B k
    hB hk hl (bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) hXY)

def imaginaryArgument (a b : PTm n) : PTm n := ofGaussian (scale a imaginaryCode) b

theorem imaginary_norm (a : PTm n) :
    Γ ⊢[PRAAx] normSq (scale a imaginaryCode) ≐ a*a := by
  apply deriveNat
  simp only [normSq_eval, re_scale, im_scale, imaginaryCode, eval_re_code, eval_im_code, ZT.toZ_ofNat]
  ipra_simps
  ring

/-- The actual finite quarter-phase chord is bounded below by (a/(16b)). -/
theorem quarter_chord (a b K : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hK : Γ ⊢[PRAAx] le one K)
    (hcap : Γ ⊢[PRAAx] le (num 16*a) (num 15*b)) :
    Γ ⊢[PRAAx] lower (qsub (scalarSum (imaginaryArgument a b) K) qone) a (num 16*b) := by
  let q := imaginaryArgument a b
  let s := scale a imaginaryCode
  have interp := ofGaussian_represents (Γ := Γ) s b hb
  have hn := imaginary_norm (Γ := Γ) a
  have hupper : Γ ⊢[PRAAx] bounded q a b :=
    bounded_of_same_denominator hb interp (le_congr hn.eqSymm (.eqRefl _) (le_refl _))
  have hlower : Γ ⊢[PRAAx] lower q a b :=
    lower_from_representation q s b a b hb hb interp
      (le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) hn.eqSymm)) (le_refl _))
  exact finite_chord q a b K (num 15) hb (le_of_eq_add (d := num 14) (by ipra_ring))
    hK hcap (ofGaussian_canonical _ _ hb) hupper hlower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootQuarterPhaseBound
