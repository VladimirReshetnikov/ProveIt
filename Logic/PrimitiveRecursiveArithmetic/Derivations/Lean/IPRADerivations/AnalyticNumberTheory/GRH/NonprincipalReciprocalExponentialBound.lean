import IPRADerivations.Analysis.Exponential.FiniteSeries.ScalarSeries.ExponentialMajorant
import IPRADerivations.Analysis.Exponential.Polynomials.GaussianRationalPolynomialExponential
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds

/-!
# Finite exponential at a reciprocal radius

The actual Gaussian rational Taylor sum inherits the cleared natural
geometric majorant. In particular, radius `1/(r+1)` yields radius
`(r+1)/r` at every finite degree.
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

private def clearedNumerator (r j : PTm n) : PTm n := Ee j (pairT one r)
private def clearedDenominator (r j : PTm n) : PTm n := fact j * pw (succ r) j
private def clearedBound (z r j : PTm n) : Fm PTm n :=
  bounded (scalarSum z j) (clearedNumerator r j) (clearedDenominator r j)

ipra_subst clearedBound [clearedNumerator,clearedDenominator,Products.fact]

private theorem pair_sum (r : PTm n) : Γ ⊢[PRAAx]
    fstT (pairT one r) + sndT (pairT one r) ≐ succ r :=
  (congrAdd (fst_pair one r) (snd_pair one r)).eqTrans (by ipra_ring)

private theorem cleared_den_positive (r j : PTm n) : Γ ⊢[PRAAx]
    le one (clearedDenominator r j) :=
  positive_product _ _ (factorial_positive j) (power_positive _ _ (Common.one_le_succ r))

private theorem cleared_den_succ (r j : PTm n) : Γ ⊢[PRAAx]
    clearedDenominator r (succ j) ≐ (succ j * succ r) * clearedDenominator r j := by
  exact (congrMul (fact_succ j zero) (pw_succ (succ r) j)).eqTrans (by
    unfold clearedDenominator
    ipra_ring)

private theorem cleared_num_succ (r j : PTm n) : Γ ⊢[PRAAx]
    clearedNumerator r (succ j) ≐ (succ j * succ r) * clearedNumerator r j + one :=
  (Ee_succ j (pairT one r)).eqTrans
    (congrAdd (congrMul (congrMul (.eqRefl _) (pair_sum r)) (.eqRefl _))
      ((congrAp2 powF (.eqRefl (succ j)) (fst_pair one r)).eqTrans
        (pw_base_one (succ j))))

private theorem reciprocal_term_bound (z r j : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z one (succ r)) : Γ ⊢[PRAAx]
    bounded (qmul (inverseFactorial j) (power z j)) one (clearedDenominator r j) := by
  have hf : Γ ⊢[PRAAx] bounded (inverseFactorial j) one (fact j) :=
    bounded_of_same_denominator (factorial_positive j) (inverse_factorial_represents j)
      (le_congr ComplexLogarithmRemainder.normSq_one.eqSymm (one_mul one).eqSymm (le_refl one))
  have h := bounded_product _ _ _ _ _ _ (factorial_positive j)
    (power_positive (succ r) j (Common.one_le_succ r)) hf
    (bounded_power z one (succ r) j (Common.one_le_succ r) hz)
  exact bound_congr (.eqRefl _) ((congrMul (.eqRefl one) (pw_base_one j)).eqTrans (one_mul one))
    (.eqRefl _) h

private theorem cleared_step (z r j : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z one (succ r)) (ih : Γ ⊢[PRAAx] clearedBound z r j) :
    Γ ⊢[PRAAx] clearedBound z r (succ j) := by
  let c := succ j * succ r
  let U := clearedNumerator r j
  let D := clearedDenominator r j
  let E := clearedDenominator r (succ j)
  have budget : Γ ⊢[PRAAx] le (U*E) ((c*U)*D) :=
    le_congr (congrMul (.eqRefl U) (cleared_den_succ r j).eqSymm)
      (by ipra_ring) (le_refl (U*(c*D)))
  have old := bounded_radius_mono _ _ _ _ _ (cleared_den_positive r j)
    (cleared_den_positive r (succ j)) budget ih
  have sum := bounded_sum_same _ _ _ _ _ (cleared_den_positive r (succ j)) old
    (reciprocal_term_bound z r (succ j) hz)
  exact bound_congr (scalar_sum_succ z j).eqSymm (cleared_num_succ r j).eqSymm (.eqRefl _) sum

private theorem cleared_bound (z r j : PTm n) (hz : Γ ⊢[PRAAx] bounded z one (succ r)) :
    Γ ⊢[PRAAx] clearedBound z r j := by
  have hz' : Γ.map Fm.shift ⊢[PRAAx] bounded (Syn.shift z) one (succ (Syn.shift r)) := by
    simpa only [Fm.shift,GaussianRationalMetric.subst_bounded,Syn.shift,ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using hz.shift
  have all : Γ ⊢[PRAAx] .all (clearedBound (Syn.shift z) (Syn.shift r) (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_clearedBound]
    · exact bound_congr (scalar_sum_zero z).eqSymm (Ee_zero (pairT one r)).eqSymm
        ((congrMul (fact_zero zero) (pw_zero (succ r))).eqTrans (one_mul one)).eqSymm qone_bounded
    · exact cleared_step _ _ _ hz'.wk Prf.hyp0
  ipra_simpa_inst [subst_clearedBound] using Prf.allE j all

/-- The finite exponential at a point of radius at most `1/(r+1)`
is bounded by `(r+1)/r`, with no restriction on the degree. -/
theorem reciprocal_scalar_sum_bounded (z r j : PTm n)
    (hr : Γ ⊢[PRAAx] le one r) (hz : Γ ⊢[PRAAx] bounded z one (succ r)) :
    Γ ⊢[PRAAx] bounded (scalarSum z j) (succ r) r := by
  let x := pairT one r
  have maj := exp_majorant (Γ := Γ) j x
  have weak := le_trans (le_add_right (sndT x * Ee j x) (fact j * pw (fstT x) (succ j))) maj
  have budget : Γ ⊢[PRAAx] le (clearedNumerator r j*r) (succ r*clearedDenominator r j) := by
    apply le_congr _ _ weak
    · exact (congrMul (snd_pair one r) (.eqRefl _)).eqTrans (by
        unfold x clearedNumerator
        ipra_ring)
    · exact (congrMul (.eqRefl _) (congrAp2 powF (.eqRefl (succ j)) (pair_sum r))).eqTrans
        ((congrMul (.eqRefl _) (pw_succ (succ r) j)).eqTrans (by
          unfold clearedDenominator
          ipra_ring))
  exact bounded_radius_mono _ _ _ _ _ (cleared_den_positive r j) hr budget (cleared_bound z r j hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalReciprocalExponentialBound
