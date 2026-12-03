import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-!
# Finite error for a chain of sampled multiplicative steps

If each new row is close to the preceding row times its sampled
factor, the exact accumulated numerator is obtained by multiplying
the previous numerator by the current factor radius and adding the
current error. The denominator is shared throughout the finite chain.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalProductChain

open_ipra
open GaussianRationalFiniteProduct (qprod product_succ product_zero subst_qprod)
open GaussianRationalHorner (qmul canonical)
open GaussianRationalMetric (distanceBounded bounded subst_distanceBounded subst_bounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono_same)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def budgetStep (A R : PTm 2) : PTm 3 :=
  inst2 A (var 0) (var 2)+inst2 R (var 0) (var 2)*var 1

/-- The actual PR recurrence for the error numerator through a prefix. -/
def chainBudget (A R : PTm 2) (k z : PTm n) : PTm n :=
  ap2 (rec2 (zero : PTm 1) (budgetStep A R)) k z

ipra_subst chainBudget

theorem budget_zero (A R : PTm 2) (z : PTm n) :
    Γ ⊢[PRAAx] chainBudget A R zero z ≐ zero := by
  simpa only [chainBudget,ConciseIPRA.PTm.subst_zero] using rec2_zero (Γ := Γ) (zero : PTm 1) (budgetStep A R) z

theorem budget_succ (A R : PTm 2) (k z : PTm n) :
    Γ ⊢[PRAAx] chainBudget A R (succ k) z ≐
      inst2 A k z+inst2 R k z*chainBudget A R k z := by
  simpa only [chainBudget,budgetStep,PTm.subst_add,PTm.subst_mul,subst_inst2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
      rec2_succ (Γ := Γ) (zero : PTm 1) (budgetStep A R) k z

/-- Each edge has its own radius and numerator, at a common positive
denominator D. Both can be computed from the same auxiliary data z. -/
def edges (X E A R : PTm 2) (N x y z D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    distanceBounded (inst2 X (succ (var 0)) (Syn.shift x))
      (qmul (inst2 X (var 0) (Syn.shift x)) (inst2 E (var 0) (Syn.shift y)))
      (inst2 A (var 0) (Syn.shift z)) (Syn.shift D) ⋏
    bounded (inst2 E (var 0) (Syn.shift y)) (inst2 R (var 0) (Syn.shift z)) one)

ipra_subst edges [Syn.subst_shift,Syn.shift_subst,one]

private theorem edge_at (X E A R : PTm 2) (N x y z D i : PTm n)
    (h : Γ ⊢[PRAAx] edges X E A R N x y z D) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] distanceBounded (inst2 X (succ i) x)
      (qmul (inst2 X i x) (inst2 E i y)) (inst2 A i z) D ⋏
      bounded (inst2 E i y) (inst2 R i z) one := by
  have e := h.allE i
  simp only [Fm.subst_imp,Fm.subst_and,subst_lt,subst_distanceBounded,subst_bounded,subst_inst2,
    GaussianRationalHorner.subst_qmul,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at e
  exact .impE e hi

private def comparison (X E A R : PTm 2) (k x y z D : PTm n) : Fm PTm n :=
  distanceBounded (inst2 X k x) (qmul (inst2 X zero x) (qprod E k y)) (chainBudget A R k z) D

ipra_subst comparison [ConciseIPRA.PTm.subst_zero]

private theorem comparison_zero (X E A R : PTm 2) (x y z D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] canonical (inst2 X zero x)) :
    Γ ⊢[PRAAx] comparison X E A R zero x y z D := by
  have eq := (qmul_congr (.eqRefl (inst2 X zero x)) (product_zero E y)).eqTrans
    (qmul_one_right _ hx)
  exact distance_congr (.eqRefl _) eq.eqSymm (budget_zero A R z).eqSymm (.eqRefl _)
    (distance_refl_zero _ D hd)

private theorem comparison_step (X E A R : PTm 2) (k x y z D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (he : Γ ⊢[PRAAx] distanceBounded (inst2 X (succ k) x)
      (qmul (inst2 X k x) (inst2 E k y)) (inst2 A k z) D ⋏
      bounded (inst2 E k y) (inst2 R k z) one)
    (ih : Γ ⊢[PRAAx] comparison X E A R k x y z D) :
    Γ ⊢[PRAAx] comparison X E A R (succ k) x y z D := by
  let F := inst2 E k y
  let U := inst2 X zero x
  let P := qprod E k y
  let V := qmul U P
  have multiplied := distance_mul_left_one hd he.andE₂ ih
  have rearranged : Γ ⊢[PRAAx] qmul F V ≐ qmul U (qprod E (succ k) y) :=
    (qmul_commutative F V).eqTrans
      ((qmul_associative U P F).eqTrans (qmul_congr (.eqRefl U) (product_succ E k y).eqSymm))
  have propagated := distance_congr (qmul_commutative F (inst2 X k x)) rearranged
    (.eqRefl _) (.eqRefl _) multiplied
  exact distance_congr (.eqRefl _) (.eqRefl _) (budget_succ A R k z).eqSymm (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hd he.andE₁ propagated)

set_option maxHeartbeats 220000 in
/-- Compose all the actual sampled transitions against the single
literal product. The proof requires no bound on the intermediate X
rows and keeps the shared error denominator unchanged. -/
theorem product_chain (X E A R : PTm 2) (N x y z D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] canonical (inst2 X zero x))
    (h : Γ ⊢[PRAAx] edges X E A R N x y z D) :
    Γ ⊢[PRAAx] distanceBounded (inst2 X N x) (qmul (inst2 X zero x) (qprod E N y)) (chainBudget A R N z) D := by
  let sh (t : PTm n) := Syn.shift t
  let P := comparison X E A R (var 0) (sh x) (sh y) (sh z) (sh D)
  have lifted : Γ.map Fm.shift ⊢[PRAAx] edges X E A R (sh N) (sh x) (sh y) (sh z) (sh D) := by
    simpa only [sh,Fm.shift,Syn.shift,subst_edges] using h.shift
  have hds : Γ.map Fm.shift ⊢[PRAAx] le one (sh D) := by simpa [sh,Fm.shift,Syn.shift] using hd.shift
  suffices bound : Γ ⊢[PRAAx] P.subst (Syn.inst N) by
    change Γ ⊢[PRAAx] comparison X E A R N x y z D
    simpa only [P,sh,subst_comparison,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using bound
  refine qfIndUpTo (P := P) N (le_QF _ _) ?_ ?_
  · simpa only [P,sh,subst_comparison,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using
      comparison_zero X E A R x y z D hd hx
  · simp only [P,sh,subst_comparison,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
    refine .impI ?_
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh N) :: P :: Γ.map Fm.shift
    have hs : Δ ⊢[PRAAx] edges X E A R (sh N) (sh x) (sh y) (sh z) (sh D) := lifted.wk.wk
    have e := edge_at X E A R (sh N) (sh x) (sh y) (sh z) (sh D) i hs (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh N))
    exact comparison_step X E A R i (sh x) (sh y) (sh z) (sh D) hds.wk.wk e Prf.hyp1

end LeanProofs.IPRA.Analysis.GaussianRationalProductChain
