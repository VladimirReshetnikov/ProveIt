import IPRADerivations.Analysis.RationalArithmetic.Powers.PowerIncrement

/-!
# A finite integration estimate for monomials

The exact sum of (i^k) over (i<N) sandwiches the endpoint (N^{k+1})
after multiplying by (k+1). The difference is nonnegative and is at
most ((k+1)N^k). This supplies a denominator-cleared left-grid error.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ArctanMonomialGrid

open_ipra
open LeanProofs.IPRA.Algebra.PowerDifference (gd power_diff gd_le)
open LeanProofs.IPRA.Analysis.PowerIncrement (power_inc_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerBody : PTm 2 := pw (var 0) (var 1)

def powerSum (k N : PTm n) : PTm n := ap2 (sumF powerBody) N k
ipra_subst powerSum

@[simp] theorem power_body_at (k i : PTm n) : inst2 powerBody i k = pw i k := by
  simp only [inst2, powerBody, pw, subst_ap2, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

theorem power_sum_succ (k N : PTm n) :
    Γ ⊢[PRAAx] powerSum k (succ N) ≐ powerSum k N + pw N k := by
  simpa only [powerSum, power_body_at] using sum_succ' (Γ := Γ) powerBody N k

private theorem cell_lower (k i : PTm n) :
    Γ ⊢[PRAAx] le (pw i (succ k) + succ k * pw i k) (pw (succ i) (succ k)) :=
  le_congr (congrAdd (.eqRefl _) (mul_comm _ one |>.eqTrans (one_mul _)))
    (congrAp2 powF (.eqRefl _) (succ_eq_add_one i).eqSymm) (power_inc_lower i one k)

private theorem cell_upper (k i : PTm n) :
    Γ ⊢[PRAAx] le (pw (succ i) (succ k)) (pw i (succ k) + succ k * pw (succ i) k) := by
  have he : Γ ⊢[PRAAx] pw (succ i) (succ k) ≐ pw i (succ k) + gd (succ i) i (succ k) := by
    ipra_lc natEq (power_diff (Γ := Γ) (succ i) i (succ k))
  exact le_congr he.eqSymm (.eqRefl _)
    (add_le_add_left _ (gd_le k (le_refl (succ i)) (le_succ_self i)))

private def sandwich (k N : PTm n) : Fm PTm n :=
  le (succ k * powerSum k N) (pw N (succ k)) ⋏
    le (pw N (succ k)) (succ k * (powerSum k N + pw N k))
ipra_subst sandwich [pw]

private theorem sandwich_zero (k : PTm n) : Γ ⊢[PRAAx] sandwich k zero := by
  have hs : Γ ⊢[PRAAx] powerSum k zero ≐ zero := sum_zero powerBody k
  have hp : Γ ⊢[PRAAx] pw zero (succ k) ≐ zero :=
    (pw_succ _ _).eqTrans (mul_zero _)
  exact .andI
    (le_congr ((congrMul (.eqRefl _) hs).eqTrans (mul_zero _)).eqSymm hp.eqSymm (le_refl zero))
    (le_congr hp.eqSymm (.eqRefl _) (zero_le _))

private theorem sandwich_step (k N : PTm n) (ih : Γ ⊢[PRAAx] sandwich k N) :
    Γ ⊢[PRAAx] sandwich k (succ N) := by
  have hl := add_le_add_right (succ k * pw N k) ih.andE₁
  have hu := add_le_add_right (succ k * pw (succ N) k) ih.andE₂
  have hsum := natEq (power_sum_succ (Γ := Γ) k N)
  refine .andI (le_trans ?_ (cell_lower k N)) (le_trans (cell_upper k N) ?_)
  · refine le_congr ?_ (.eqRefl _) hl
    apply deriveNat
    ipra_simps
    rw [hsum]
    ring
  · refine le_congr (.eqRefl _) ?_ hu
    apply deriveNat
    ipra_simps
    rw [hsum]
    ring

/-- The exact natural fold of the left-hand monomial samples. -/
theorem power_sum_sandwich (k N : PTm n) :
    Γ ⊢[PRAAx] le (succ k * powerSum k N) (pw N (succ k)) ⋏
      le (pw N (succ k)) (succ k * (powerSum k N + pw N k)) := by
  have all : Γ ⊢[PRAAx] .all (sandwich (Syn.shift k) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, le_QF _ _⟩) [subst_sandwich]
    · exact sandwich_zero k
    · exact sandwich_step (Syn.shift k) (var 0) Prf.hyp0
  change Γ ⊢[PRAAx] sandwich k N
  ipra_simpa_inst [subst_sandwich] using all.allE N

def deficit (k N : PTm n) : PTm n := monus (pw N (succ k)) (succ k * powerSum k N)
ipra_subst deficit [pw]

theorem deficit_eq (k N : PTm n) :
    Γ ⊢[PRAAx] pw N (succ k) ≐ succ k * powerSum k N + deficit k N :=
  eq_add_of_le (power_sum_sandwich k N).andE₁

theorem deficit_bound (k N : PTm n) :
    Γ ⊢[PRAAx] le (deficit k N) (succ k * pw N k) := by
  have hu := (power_sum_sandwich (Γ := Γ) k N).andE₂
  have he := natEq (deficit_eq (Γ := Γ) k N)
  ipra_simps
  ipra_le sl hu using linear_combination he

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ArctanMonomialGrid
