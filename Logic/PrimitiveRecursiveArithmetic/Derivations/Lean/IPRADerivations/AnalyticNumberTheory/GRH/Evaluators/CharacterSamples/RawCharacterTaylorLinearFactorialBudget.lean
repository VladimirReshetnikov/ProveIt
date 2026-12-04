import IPRADerivations.Analysis.Exponential.Estimates.GaussianExponentialLinearCutoff

/-!
# A linear term-count guard for the Taylor comparison

The positive exponential bound at twice the input radius gives a
factorial estimate for the requested term. A linear bound in the radius
and target precision pays the entire coefficient-side tail guard.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterTaylorLinearFactorialBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem majorant (B : PTm n) :
    Γ ⊢[PRAAx] le (pw (num 3) (two*B)) (unit (num 4*B)) := by
  have base : Γ ⊢[PRAAx] le (num 3 : PTm n) (two*two) := le_of_eq_add (d := one) (by ipra_ring)
  have size : Γ ⊢[PRAAx] pw (two*two) (two*B) ≐ unit (num 4*B) :=
    (pw_mul_bases two two (two*B)).eqTrans
      ((pw_add two (two*B) (two*B)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _)))
  exact le_congr (.eqRefl _) size (pw_le_pw (two*B) base)

/-- A term count at least p+1+4B supplies both guards of the common
Taylor row at radius B. -/
theorem factorial_guards_of_linear_cutoff (p B M : PTm n)
    (hM : Γ ⊢[PRAAx] le (succ p+num 4*B) M) :
    Γ ⊢[PRAAx] le (two*B) (succ M) ⋏ le ((two*pw B M)*unit p) (fact M) := by
  let F := fact M
  let C := unit (num 4*B)
  let X := pw B M
  have linear : Γ ⊢[PRAAx] le (two : PTm n) (num 4) :=
    le_of_eq_add (d := two) (by ipra_ring)
  have r := le_trans (mul_le_mul_right B linear) (le_add_left (num 4*B) (succ p))
  refine .andI (le_trans (le_trans r hM) (le_succ_self M)) ?_
  have hpos : Γ ⊢[PRAAx] le one M :=
    le_trans (Common.one_le_succ p) (le_trans (le_add_right (succ p) (num 4*B)) hM)
  have e := (Common.pos_of_one_le hpos).eqSymm
  have f : Γ ⊢[PRAAx] fact (succ (pred M)) ≐ F := by
    ipra_congr (fact (var 0) : PTm 1) with [e] using [fact]
  have base := le_congr (congrAp2 powF e (.eqRefl (two*B)))
    ((congrMul (.eqRefl _) f).eqTrans (mul_comm _ F))
    (GaussianExponentialLinearCutoff.term_le (Γ := Γ) (two*B) (pred M))
  have term := le_trans base (mul_le_mul_left F (majorant B))
  have order := mul_le_mul_right X (pw_le_pw_exp (le_succ_self one) hM)
  have inPower : Γ ⊢[PRAAx] unit M*X ≐ pw (two*B) M := (pw_mul_bases two B M).eqSymm
  have small : Γ ⊢[PRAAx] unit (succ p+num 4*B)*X ≐ C*((two*X)*unit p) := by
    have expand := (pw_add (Γ := Γ) two (succ p) (num 4*B)).eqTrans
      (congrMul (pw_succ two p) (.eqRefl C))
    exact (congrMul expand (.eqRefl X)).eqTrans (by unfold unit; ipra_ring)
  exact Common.mul_cancel_le (unit_positive (num 4*B))
    (le_congr small (mul_comm F C) (le_trans (le_congr (.eqRefl _) inPower order) term))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterTaylorLinearFactorialBudget
