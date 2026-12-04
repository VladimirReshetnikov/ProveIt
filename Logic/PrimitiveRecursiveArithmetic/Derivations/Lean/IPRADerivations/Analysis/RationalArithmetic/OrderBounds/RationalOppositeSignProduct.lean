import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalSyntheticBounds

/-! Signed rational order at zero for native represented values and products. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.Analysis.RationalOppositeSignProduct

open_ipra
open RationalArgmin (denominator_positive rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply order_of_representations represents)
open RationalRepresentations (represents_multiply represents_self)
open RationalSupMetric (numeratorOf denominatorOf)
open GaussianRationalL1 (nonnegative_of_lower)
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative natCode_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem nonpositive_of_representation (r : PTm n) (a : ZT n) (D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hr : Γ ⊢[PRAAx] represents r a D) (ha : Γ ⊢[PRAAx] le a.pos a.neg) :
    Γ ⊢[PRAAx] rationalLE r (natCode zero) := by
  apply order_of_representations _ _ _ _ _ _ hr (natCode_represents zero) hD (le_refl one)
  refine zle_of_toZ (u := a*ZT.ofNat one) (v := ZT.ofNat zero*ZT.ofNat D) (monus a.neg a.pos) ?_
  have e := natEq (eq_add_of_le ha)
  simp only [ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [ZT.toZ]
  ipra_simps
  linear_combination -e

theorem nonnegative_of_representation (r : PTm n) (a : ZT n) (D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hr : Γ ⊢[PRAAx] represents r a D) (ha : Γ ⊢[PRAAx] le a.neg a.pos) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) r := by
  apply order_of_representations _ _ _ _ _ _ (natCode_represents zero) hr (le_refl one) hD
  refine zle_of_toZ (u := ZT.ofNat zero*ZT.ofNat D) (v := a*ZT.ofNat one) (monus a.pos a.neg) ?_
  have e := natEq (eq_add_of_le ha)
  simp only [ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [ZT.toZ]
  ipra_simps
  linear_combination -e

theorem multiply_nonpos_of_nonpos_of_nonneg (a b : PTm n)
    (ha : Γ ⊢[PRAAx] rationalLE a (natCode zero)) (hb : Γ ⊢[PRAAx] rationalLE (natCode zero) b) :
    Γ ⊢[PRAAx] rationalLE (multiply a b) (natCode zero) := by
  have sign := nonnegative_of_lower _ _ (natCode_nonnegative zero) hb
  have upper := RationalAlgebra.multiply_monotone_right a (natCode zero) b sign ha
  have zeroProduct := represents_multiply (Γ := Γ) (natCode zero) b _ _ one (denominatorOf b)
    (natCode_represents zero) (represents_self b)
  have zeroBound : Γ ⊢[PRAAx] rationalLE (multiply (natCode zero) b) (natCode zero) := by
    apply order_of_representations _ _ _ _ _ _ zeroProduct (natCode_represents zero)
      (le_congr (.eqRefl _) (one_mul _).eqSymm (denominator_positive b)) (le_refl one)
    refine zle_of_toZ (u := (ZT.ofNat zero*numeratorOf b)*ZT.ofNat one)
      (v := ZT.ofNat zero*ZT.ofNat (one*denominatorOf b)) zero ?_
    simp only [ZT.toZ_mul,ZT.toZ_ofNat]
    ipra_simps
    ring
  exact transitive upper zeroBound

theorem multiply_nonpos_of_nonneg_of_nonpos (a b : PTm n)
    (ha : Γ ⊢[PRAAx] rationalLE (natCode zero) a) (hb : Γ ⊢[PRAAx] rationalLE b (natCode zero)) :
    Γ ⊢[PRAAx] rationalLE (multiply a b) (natCode zero) :=
  rationalLE_congr (RationalAlgebra.multiply_commutative b a) (.eqRefl _)
    (multiply_nonpos_of_nonpos_of_nonneg b a hb ha)

end LeanProofs.IPRA.Analysis.RationalOppositeSignProduct
