import IPRADerivations.Analysis.Logarithm.FiniteSeries.Remainders.GaussianFiniteLogarithmTaylorRemainder
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialDilation

/-! # Finite Mercator polynomials for the counted-disk factors -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianFiniteLogarithmPolynomial (polynomial polynomial_length polynomial_evaluation value)
open GaussianFiniteLogarithmTaylorRemainder (numerator denominator denominator_positive remainder)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation)
open GaussianBalancedRadiusSyntax (unit unit_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A common cutoff on a disk with contraction denominator N. -/
def terms (N k : PTm n) : PTm n := N*unit k
ipra_subst terms

def table (slope d : PTm n) : PTm n := dilated (polynomial d) d slope

theorem table_length (slope d : PTm n) : Γ ⊢[PRAAx] length (table slope d) ≐ succ d :=
  dilated_length _ _ _

/-- The dilated coefficient table evaluates the exact original finite
Mercator sum at the indicated linear factor. -/
theorem table_value (slope d ξ : PTm n) :
    Γ ⊢[PRAAx] evaluate (table slope d) ξ ≐ value d (qmul slope ξ) :=
  (dilation_evaluation _ _ _ _ (polynomial_length d)).eqTrans (polynomial_evaluation d (qmul slope ξ))

/-- The denominator factor from the first omitted exponent pays the
requested error uniformly for every strictly contracting rational radius. -/
theorem cutoff_pays (R N k : PTm n)
    (hRN : Γ ⊢[PRAAx] lt R N) :
    Γ ⊢[PRAAx] le (numerator R (terms N k)*unit k) (denominator R N (terms N k)) := by
  let m := terms N k
  let gap := monus N R
  have hg : Γ ⊢[PRAAx] le one gap := Common.one_le_monus_of_lt R N hRN
  have hR : Γ ⊢[PRAAx] le R N := le_of_lt hRN
  have n₁ : Γ ⊢[PRAAx] le (R*unit k) (succ m*gap) :=
    le_trans (mul_le_mul_right (unit k) hR)
      (le_trans (le_succ_self m)
        (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (succ m) hg)))
  have powers : Γ ⊢[PRAAx] le (pw R m) (pw N m) := pw_le_pw m hR
  have product := LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono n₁ powers
  have read : Γ ⊢[PRAAx] numerator R m*unit k ≐ (R*unit k)*pw R m :=
    (congrMul (pw_succ R m) (.eqRefl _)).eqTrans (by ipra_ring)
  exact le_congr read.eqSymm (.eqRefl _) product

/-- Every longer original finite Mercator sum is within the same paid
error of the computed dilated polynomial on the closed unit disk. -/
theorem paid_table_tail (slope ξ R N k r : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hRN : Γ ⊢[PRAAx] lt R N) (hslope : Γ ⊢[PRAAx] bounded slope R N)
    (hξ : Γ ⊢[PRAAx] bounded ξ one one) :
    Γ ⊢[PRAAx] distanceBounded (value (terms N k+r) (qmul slope ξ))
      (evaluate (table slope (terms N k)) ξ) one (unit k) := by
  let m := terms N k
  let w := qmul slope ξ
  have bound : Γ ⊢[PRAAx] bounded w R N :=
    bound_congr (.eqRefl _) (Common.mul_one_right _) (.eqRefl _)
      (bounded_product_one_right hN hslope hξ)
  have tail := remainder m r w R N hN hRN bound
  exact distance_radius_mono _ _ _ _ _ _
    (denominator_positive R N m hN hRN) (unit_positive k)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (cutoff_pays R N k hRN))
    (distance_congr (.eqRefl _) (table_value slope m ξ).eqSymm (.eqRefl _) (.eqRefl _) tail)

theorem actual_paid_dilated_Mercator_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    ((le one (var 2) ⋏ lt (var 3) (var 2) ⋏
        bounded (var 5) (var 3) (var 2) ⋏ bounded (var 4) one one) ⟶
      distanceBounded (value (terms (var 2) (var 1)+var 0) (qmul (var 5) (var 4)))
        (evaluate (table (var 5) (terms (var 2) (var 1))) (var 4)) one (unit (var 1))) :=
  closeUniv 6 (.impI (paid_table_tail _ _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorPolynomial
