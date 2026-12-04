import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalWeightedExponentialTail

/-! A linear degree payment for the original weighted Taylor row.
Five powers of the three-quarter contraction pay two dyadic bits. -/

set_option autoImplicit false
set_option maxHeartbeats 120000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalWeightedRowBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded distanceBounded)
open GaussianCoefficientNameBounds (unit bounded_radius_mono_one)
open RetainedExponentialFoldComparison (finiteWeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scale (V : PTm n) : PTm n := succ (quo V (num 3))
def inner (V : PTm n) : PTm n := num 3*scale V
def outer (V : PTm n) : PTm n := num 4*scale V
ipra_subst scale [PTm.subst_num]
ipra_subst outer [PTm.subst_num]

theorem inner_ge (V : PTm n) : Γ ⊢[PRAAx] le V (inner V) :=
  le_of_lt (Division.lt_mul_succ_quo (.eqRefl (num 3 : PTm n)))

theorem outer_ge_inner (V : PTm n) : Γ ⊢[PRAAx] le (inner V) (outer V) :=
  le_of_eq_add (d := scale V) (by unfold inner outer; ipra_ring)

theorem outer_positive (V : PTm n) : Γ ⊢[PRAAx] le one (outer V) := by
  have hs : Γ ⊢[PRAAx] le one (scale V) := Common.one_le_succ _
  exact le_trans hs (le_trans (le_of_eq_add (d := two*scale V) (by unfold inner; ipra_ring))
    (outer_ge_inner V))

private theorem block_bound (V : PTm n) :
    Γ ⊢[PRAAx] le (num 4*pw (inner V) (num 5)) (pw (outer V) (num 5)) := by
  let x := scale V
  let P := pw x (num 5)
  have left : Γ ⊢[PRAAx] num 4*pw (inner V) (num 5) ≐ num 972*P :=
    (congrMul (.eqRefl _) ((pw_mul_bases (num 3) x (num 5)).eqTrans
      (congrMul (pw_numeral 3 5) (.eqRefl _)))).eqTrans (by ipra_ring)
  have right : Γ ⊢[PRAAx] pw (outer V) (num 5) ≐ num 1024*P :=
    (pw_mul_bases (num 4) x (num 5)).eqTrans (congrMul (pw_numeral 4 5) (.eqRefl _))
  exact le_congr left.eqSymm right.eqSymm
    (mul_le_mul_right P (le_of_eq_add (d := num 52) (by ipra_ring)))

/-- Blocks of five weighted terms pay two exact dyadic bits each. -/
theorem contraction_budget (V M : PTm n) :
    Γ ⊢[PRAAx] le (pw (inner V) M*unit (two*quo M (num 5))) (pw (outer V) M) := by
  let f : PTm n := num 5
  let m := quo M f
  let r := rem M f
  let v := inner V
  let R := outer V
  have hM : Γ ⊢[PRAAx] M ≐ f*m+r := (div_mod_at (.eqRefl f)).andE₁
  have factor (a : PTm n) : Γ ⊢[PRAAx] pw a M ≐ pw (pw a f) m*pw a r :=
    (congrAp2 powF hM (.eqRefl _)).eqTrans ((pw_add a (f*m) r).eqTrans
      (congrMul (pw_pow a f m).eqSymm (.eqRefl _)))
  have scale_eq : Γ ⊢[PRAAx] unit (two*m) ≐ pw (num 4) m :=
    (pw_pow two two m).eqSymm.eqTrans (congrAp2 powF (.eqRefl _) (pw_numeral 2 2))
  have left : Γ ⊢[PRAAx] pw v M*unit (two*m) ≐ pw (num 4*pw v f) m*pw v r :=
    (congrMul (factor v) scale_eq).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] (pw (pw v f) m*pw v r)*pw (num 4) m ≐
        (pw (num 4) m*pw (pw v f) m)*pw v r).eqTrans
        (congrMul (pw_mul_bases (num 4) (pw v f) m).eqSymm (.eqRefl _)))
  have h1 := pw_le_pw m (block_bound (Γ := Γ) V)
  have h2 := pw_le_pw r (outer_ge_inner (Γ := Γ) V)
  exact le_congr left.eqSymm (factor R).eqSymm
    (le_trans (mul_le_mul_right (pw v r) h1) (mul_le_mul_left (pw (pw R f) m) h2))

/-- A dyadic bound on the actual index pays the enlarged exponential
argument, and the remaining degree pays the required row precision. -/
theorem linear_payment (N A V M B s : PTm n)
    (hAR : Γ ⊢[PRAAx] le A (outer V)) (hN : Γ ⊢[PRAAx] le N (unit B))
    (h : Γ ⊢[PRAAx] le (s+B*monus (outer V) A) (two*quo M (num 5))) :
    Γ ⊢[PRAAx] le ((pw (inner V) M*pw N (outer V))*unit s) (pw N A*pw (outer V) M) := by
  let v := inner V
  let R := outer V
  let E := monus R A
  let Q := unit (two*quo M (num 5))
  have w := pw_le_pw E hN
  have e : Γ ⊢[PRAAx] pw (unit B) E ≐ unit (B*E) := pw_pow two B E
  have first : Γ ⊢[PRAAx] le (pw N E*unit s) Q :=
    le_trans (le_congr (.eqRefl _) ((congrMul e (.eqRefl _)).eqTrans
      ((mul_comm _ _).eqTrans (pw_add two s (B*E)).eqSymm)) (mul_le_mul_right (unit s) w))
      (GaussianExponentialReference.unit_monotone h)
  have pr : Γ ⊢[PRAAx] pw N A*pw N E ≐ pw N R :=
    (pw_add N A E).eqSymm.eqTrans (congrAp2 powF (eq_add_of_le hAR).eqSymm (.eqRefl _))
  have left : Γ ⊢[PRAAx] (pw N A*pw v M)*(pw N E*unit s) ≐ (pw v M*pw N R)*unit s :=
    (by ipra_ring : Γ ⊢[PRAAx] (pw N A*pw v M)*(pw N E*unit s) ≐
      (pw v M*(pw N A*pw N E))*unit s).eqTrans (congrMul (congrMul (.eqRefl _) pr) (.eqRefl _))
  have second := mul_le_mul_left (pw N A) (contraction_budget (Γ := Γ) V M)
  exact le_trans (le_congr left (.eqRefl _) (mul_le_mul_left (pw N A*pw v M) first))
    (le_congr (by ipra_ring) (.eqRefl _) second)

theorem original_weighted_row_tail (p A V d L z N B s : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hAR : Γ ⊢[PRAAx] le A (outer V))
    (hz : Γ ⊢[PRAAx] bounded z V one) (hNB : Γ ⊢[PRAAx] le N (unit B))
    (h : Γ ⊢[PRAAx] le (s+B*monus (outer V) A) (two*quo (succ d) (num 5))) :
    Γ ⊢[PRAAx] distanceBounded (finiteWeight A p (d+L) z N) (finiteWeight A p d z N) one (unit s) :=
  PrincipalWeightedExponentialTail.finite_weight_paid p A (inner V) (outer V) d L z N s hN
    (outer_positive V) (outer_ge_inner V) (bounded_radius_mono_one (inner_ge V) hz)
    (linear_payment N A V (succ d) B s hAR hNB h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalWeightedRowBudget
