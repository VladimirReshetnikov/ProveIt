import IPRADerivations.Algebra.PowerDifference
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialTermBound
import IPRADerivations.Analysis.RationalArithmetic.Grids.RationalCubeMidpoint

/-!
# Positive factorial coefficient variation with a cleared denominator

For nonnegative rational inputs at a common denominator, the finite
geometric power difference supplies the derivative bound with the
original factorial. Its rate is the increment times the preceding
coefficient at the larger input.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalPositiveCoefficientIncrement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Algebra.PowerDifference (gd gd_le power_diff)
open ComplexLogarithmRemainder (oneCode mul)
open GaussianDominantPairAlgebra (radiusNumerator radiusPoint radius_represents radius_power_represents radius_numerator_norm)
open GaussianRationalHorner (canonical canonical_unique ofGaussian_canonical positive_product qmul_represents
  represents represents_congr scalar_congr)
open GaussianRationalMetric (bounded_of_same_denominator comparison_to_cleared distanceBounded qsub_represents)
open GaussianRationalPolynomialExponential (inverseFactorial inverse_factorial_represents factorial_positive)
open GaussianScalarExponentialDiagonal (coefficient coefficient_congr)
open RationalArgmin (rationalLE)
open RationalCubeMidpoint (fraction fraction_represents)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- The numerator of a positive power increment is the cleared
geometric factor times the increment. -/
theorem natural_power_increment_eq (A H j : PTm n) : Γ ⊢[PRAAx]
    pw (A+H) (succ j) ≐ pw A (succ j)+H*gd (A+H) A (succ j) := by
  ipra_lc natEq (power_diff (Γ := Γ) (A+H) A (succ j))

theorem natural_power_increment_bound (A H j : PTm n) : Γ ⊢[PRAAx]
    le (H*gd (A+H) A (succ j)) (H*(succ j*pw (A+H) j)) :=
  mul_le_mul_left H (gd_le j (le_refl (A+H)) (le_add_right A H))

/-- Exact representation of the positive factorial coefficient at a
Gaussian rational with natural real numerator. -/
theorem coefficient_representation (u A D j : PTm n) (hc : Γ ⊢[PRAAx] canonical u)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] represents u (radiusNumerator A) D) :
    Γ ⊢[PRAAx] represents (coefficient u j) (radiusNumerator (pw A j)) (fact j*pw D j) := by
  have e := canonical_unique u (radiusPoint A D) (radiusNumerator A) D hc
    (ofGaussian_canonical _ _ hD) hD h (radius_represents A D hD)
  have raw := qmul_represents _ _ _ _ _ _ (factorial_positive j) (GaussianFactorBudget.power_positive D j hD)
    (inverse_factorial_represents j) (radius_power_represents A D j hD)
  have value : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (mul oneCode (radiusNumerator (pw A j)))
      (radiusNumerator (pw A j)) := by
    apply GaussianRootAlgebra.equal_of_values
    · simp only [GaussianRootAlgebra.re_mul,GaussianRootAlgebra.re_one,GaussianRootAlgebra.im_one]
      ring
    · simp only [GaussianRootAlgebra.im_mul,GaussianRootAlgebra.re_one,GaussianRootAlgebra.im_one]
      ring
  exact represents_congr (coefficient_congr e.eqSymm (.eqRefl j)) value (.eqRefl _) raw

theorem coefficient_scalar_representation (u A D j : PTm n) (hc : Γ ⊢[PRAAx] canonical u)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] represents u (radiusNumerator A) D) :
    Γ ⊢[PRAAx] RationalArithmetic.represents (fstT (coefficient u j)) (ZT.ofNat (pw A j))
      (fact j*pw D j) := by
  apply scalar_congr (.eqRefl _) _ (.eqRefl _) (coefficient_representation u A D j hc hD h).andE₁
  apply ZT.derive
  simp only [radiusNumerator,ComplexLogarithmRemainder.eval_re_code]

/-- The factorial in the difference cancels the length of the cleared
geometric sum, retaining the genuine preceding coefficient's budget. -/
theorem coefficient_distance_at_common_denominator (u v A H D j : PTm n)
    (hu : Γ ⊢[PRAAx] canonical u) (hv : Γ ⊢[PRAAx] canonical v)
    (hD : Γ ⊢[PRAAx] le one D)
    (huv : Γ ⊢[PRAAx] represents u (radiusNumerator A) D)
    (hvv : Γ ⊢[PRAAx] represents v (radiusNumerator (A+H)) D) :
    Γ ⊢[PRAAx] distanceBounded (coefficient v (succ j)) (coefficient u (succ j))
      (H*pw (A+H) j) (D*(fact j*pw D j)) := by
  let F := fact (succ j)*pw D (succ j)
  let E := D*(fact j*pw D j)
  let G := gd (A+H) A (succ j)
  have hF := positive_product (Γ := Γ) _ _ (factorial_positive (succ j))
    (GaussianFactorBudget.power_positive D (succ j) hD)
  have hE := positive_product (Γ := Γ) _ _ hD
    (positive_product _ _ (factorial_positive j) (GaussianFactorBudget.power_positive D j hD))
  have raw := qsub_represents _ _ _ _ F hF
    (coefficient_representation v (A+H) D (succ j) hv hD hvv)
    (coefficient_representation u A D (succ j) hu hD huv)
  have value : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (GaussianRootAlgebra.sub (radiusNumerator (pw (A+H) (succ j)))
        (radiusNumerator (pw A (succ j)))) (radiusNumerator (H*G)) := by
    apply GaussianRootAlgebra.equal_of_values
    · simp only [GaussianRootAlgebra.re_sub,radiusNumerator,ComplexLogarithmRemainder.eval_re_code,ZT.toZ_ofNat]
      have equation := natEq (natural_power_increment_eq (Γ := Γ) A H j)
      simp only [LeanProofs.IPRA.Q.mk_add,LeanProofs.IPRA.Q.mk_mul,map_add,map_mul] at equation
      dsimp only [G]
      ipra_simps
      linear_combination equation
    · simp only [GaussianRootAlgebra.im_sub,radiusNumerator,ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat]
      ipra_simps
      all_goals ring
  have rep := represents_congr (.eqRefl _) value (.eqRefl _) raw
  have coarse := bounded_of_same_denominator hF rep
    (le_congr (radius_numerator_norm (H*G)).eqSymm (.eqRefl _) (le_refl ((H*G)*(H*G))))
  have fe : Γ ⊢[PRAAx] F ≐ succ j*E :=
    (congrMul (fact_succ j zero) (pw_succ D j)).eqTrans (by dsimp only [E]; ipra_ring)
  have pay : Γ ⊢[PRAAx] le ((H*G)*E) ((H*pw (A+H) j)*F) :=
    le_congr (by ipra_ring) ((by ipra_ring : Γ ⊢[PRAAx]
      (H*(succ j*pw (A+H) j))*E ≐ (H*pw (A+H) j)*(succ j*E)).eqTrans
        (congrMul (.eqRefl _) fe.eqSymm))
      (mul_le_mul_right E (natural_power_increment_bound A H j))
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hF hE pay coarse

/-- If the preceding coefficient at the larger input has a stated
bound, the next coefficient varies by at most that bound times H/D. -/
theorem coefficient_distance_of_order (u v A H D j P E : PTm n)
    (hu : Γ ⊢[PRAAx] canonical u) (hv : Γ ⊢[PRAAx] canonical v)
    (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (huv : Γ ⊢[PRAAx] represents u (radiusNumerator A) D)
    (hvv : Γ ⊢[PRAAx] represents v (radiusNumerator (A+H)) D)
    (horder : Γ ⊢[PRAAx] rationalLE (fstT (coefficient v j)) (fraction P E)) :
    Γ ⊢[PRAAx] distanceBounded (coefficient v (succ j)) (coefficient u (succ j)) (H*P) (D*E) := by
  let R := pw (A+H) j
  let F := fact j*pw D j
  have hF := positive_product (Γ := Γ) _ _ (factorial_positive j) (GaussianFactorBudget.power_positive D j hD)
  have hc := comparison_to_cleared _ _ R P F E (coefficient_scalar_representation v (A+H) D j hv hD hvv)
    (fraction_represents P E hE) horder
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _
    (positive_product _ _ hD hF) (positive_product _ _ hD hE)
    (le_congr (by ipra_ring) (by dsimp only [F]; ipra_ring) (mul_le_mul_left (H*D) hc))
    (coefficient_distance_at_common_denominator u v A H D j hu hv hD huv hvv)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalPositiveCoefficientIncrement
