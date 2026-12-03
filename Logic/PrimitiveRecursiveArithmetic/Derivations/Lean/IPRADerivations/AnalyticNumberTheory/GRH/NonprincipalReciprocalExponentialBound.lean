import IPRADerivations.Analysis.Exponential.FiniteSeries.ScalarSeries.ExponentialMajorant
import IPRADerivations.Analysis.Exponential.Polynomials.GaussianRationalPolynomialExponential
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds

/-!
# Finite exponential at a radius below one

The actual Gaussian rational Taylor sum inherits the cleared natural
geometric majorant. A radius `A/(A+B)` with positive gap `B`
yields radius `(A+B)/B` at every finite degree.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalReciprocalExponentialBound

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open ExponentialMajorant (Ee Ee_zero Ee_succ exp_majorant)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianFactorBudget (power_positive)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded bounded_of_same_denominator)
open GaussianRationalPolynomialExponential
  (inverseFactorial inverse_factorial_represents factorial_positive scalarSum
    scalar_sum_zero scalar_sum_succ)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_power power qone_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def clearedNumerator (A B j : PTm n) : PTm n := Ee j (pairT A B)
private def clearedDenominator (A B j : PTm n) : PTm n := fact j * pw (A+B) j
private def clearedBound (z A B j : PTm n) : Fm PTm n :=
  bounded (scalarSum z j) (clearedNumerator A B j) (clearedDenominator A B j)

ipra_subst clearedBound [clearedNumerator,clearedDenominator,Products.fact]

private theorem pair_sum (A B : PTm n) : Γ ⊢[PRAAx]
    fstT (pairT A B) + sndT (pairT A B) ≐ A+B :=
  congrAdd (fst_pair A B) (snd_pair A B)

private theorem cleared_den_positive (A B j : PTm n) (hD : Γ ⊢[PRAAx] le one (A+B)) :
    Γ ⊢[PRAAx] le one (clearedDenominator A B j) :=
  positive_product _ _ (factorial_positive j) (power_positive _ _ hD)

private theorem cleared_den_succ (A B j : PTm n) : Γ ⊢[PRAAx]
    clearedDenominator A B (succ j) ≐ (succ j * (A+B)) * clearedDenominator A B j := by
  exact (congrMul (fact_succ j zero) (pw_succ (A+B) j)).eqTrans (by
    unfold clearedDenominator
    ipra_ring)

private theorem cleared_num_succ (A B j : PTm n) : Γ ⊢[PRAAx]
    clearedNumerator A B (succ j) ≐ (succ j * (A+B)) * clearedNumerator A B j + pw A (succ j) :=
  (Ee_succ j (pairT A B)).eqTrans
    (congrAdd (congrMul (congrMul (.eqRefl _) (pair_sum A B)) (.eqRefl _))
      (congrAp2 powF (.eqRefl (succ j)) (fst_pair A B)))

private theorem term_bound (z A B j : PTm n) (hD : Γ ⊢[PRAAx] le one (A+B))
    (hz : Γ ⊢[PRAAx] bounded z A (A+B)) : Γ ⊢[PRAAx]
    bounded (qmul (inverseFactorial j) (power z j)) (pw A j) (clearedDenominator A B j) := by
  have hf : Γ ⊢[PRAAx] bounded (inverseFactorial j) one (fact j) :=
    bounded_of_same_denominator (factorial_positive j) (inverse_factorial_represents j)
      (le_congr ComplexLogarithmRemainder.normSq_one.eqSymm (one_mul one).eqSymm (le_refl one))
  have h := bounded_product _ _ _ _ _ _ (factorial_positive j)
    (power_positive (A+B) j hD) hf (bounded_power z A (A+B) j hD hz)
  exact bound_congr (.eqRefl _) (one_mul (pw A j)) (.eqRefl _) h

private theorem cleared_step (z A B j : PTm n) (hD : Γ ⊢[PRAAx] le one (A+B))
    (hz : Γ ⊢[PRAAx] bounded z A (A+B)) (ih : Γ ⊢[PRAAx] clearedBound z A B j) :
    Γ ⊢[PRAAx] clearedBound z A B (succ j) := by
  let c := succ j * (A+B)
  let U := clearedNumerator A B j
  let D := clearedDenominator A B j
  let E := clearedDenominator A B (succ j)
  have budget : Γ ⊢[PRAAx] le (U*E) ((c*U)*D) :=
    le_congr (congrMul (.eqRefl U) (cleared_den_succ A B j).eqSymm)
      (by ipra_ring) (le_refl (U*(c*D)))
  have old := bounded_radius_mono _ _ _ _ _ (cleared_den_positive A B j hD)
    (cleared_den_positive A B (succ j) hD) budget ih
  have sum := bounded_sum_same _ _ _ _ _ (cleared_den_positive A B (succ j) hD) old
    (term_bound z A B (succ j) hD hz)
  exact bound_congr (scalar_sum_succ z j).eqSymm (cleared_num_succ A B j).eqSymm (.eqRefl _) sum

private theorem cleared_bound (z A B j : PTm n) (hD : Γ ⊢[PRAAx] le one (A+B))
    (hz : Γ ⊢[PRAAx] bounded z A (A+B)) : Γ ⊢[PRAAx] clearedBound z A B j := by
  have hD' : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift A+Syn.shift B) := by
    simpa only [Fm.shift,subst_le,Syn.shift,PTm.subst_add,ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using hD.shift
  have hz' : Γ.map Fm.shift ⊢[PRAAx] bounded (Syn.shift z) (Syn.shift A) (Syn.shift A+Syn.shift B) := by
    simpa only [Fm.shift,GaussianRationalMetric.subst_bounded,Syn.shift,PTm.subst_add] using hz.shift
  have all : Γ ⊢[PRAAx] .all (clearedBound (Syn.shift z) (Syn.shift A) (Syn.shift B) (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_clearedBound]
    · exact bound_congr (scalar_sum_zero z).eqSymm (Ee_zero (pairT A B)).eqSymm
        ((congrMul (fact_zero zero) (pw_zero (A+B))).eqTrans (one_mul one)).eqSymm qone_bounded
    · exact cleared_step _ _ _ _ hD'.wk hz'.wk Prf.hyp0
  ipra_simpa_inst [subst_clearedBound] using Prf.allE j all

/-- At radius `A/(A+B)` every finite exponential sum has radius at most
`(A+B)/B`, where `B` is a positive natural number. -/
theorem geometric_scalar_sum_bounded (z A B j : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hz : Γ ⊢[PRAAx] bounded z A (A+B)) :
    Γ ⊢[PRAAx] bounded (scalarSum z j) (A+B) B := by
  let x := pairT A B
  have hD := le_trans hB (le_add_left B A)
  have maj := exp_majorant (Γ := Γ) j x
  have weak := le_trans (le_add_right (sndT x * Ee j x) (fact j * pw (fstT x) (succ j))) maj
  have budget : Γ ⊢[PRAAx] le (clearedNumerator A B j*B) ((A+B)*clearedDenominator A B j) := by
    apply le_congr _ _ weak
    · exact (congrMul (snd_pair A B) (.eqRefl _)).eqTrans (by
        unfold x clearedNumerator
        ipra_ring)
    · exact (congrMul (.eqRefl _) (congrAp2 powF (.eqRefl (succ j)) (pair_sum A B))).eqTrans
        ((congrMul (.eqRefl _) (pw_succ (A+B) j)).eqTrans (by
          unfold clearedDenominator
          ipra_ring))
  exact bounded_radius_mono _ _ _ _ _ (cleared_den_positive A B j hD) hB budget
    (cleared_bound z A B j hD hz)

/-- The finite exponential at a point of radius at most `1/(r+1)`
is bounded by `(r+1)/r`, with no restriction on the degree. -/
theorem reciprocal_scalar_sum_bounded (z r j : PTm n)
    (hr : Γ ⊢[PRAAx] le one r) (hz : Γ ⊢[PRAAx] bounded z one (succ r)) :
    Γ ⊢[PRAAx] bounded (scalarSum z j) (succ r) r := by
  have e : Γ ⊢[PRAAx] one+r ≐ succ r := by ipra_ring
  exact bound_congr (.eqRefl _) e (.eqRefl _)
    (geometric_scalar_sum_bounded z one r j hr (bound_congr (.eqRefl _) (.eqRefl _) e.eqSymm hz))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalReciprocalExponentialBound
