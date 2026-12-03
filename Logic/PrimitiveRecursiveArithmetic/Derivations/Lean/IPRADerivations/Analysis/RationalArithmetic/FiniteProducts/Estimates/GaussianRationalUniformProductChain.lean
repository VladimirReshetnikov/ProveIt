import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalProductChain

/-!
# Uniform error and radius for a sampled product chain

With a common edge numerator A and factor radius R ≥ 1, the finite
error numerator is bounded by N A R^N. This permits choosing a single
precision for all of the sampled edges.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalProductChain

open_ipra
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalHorner (qmul canonical)
open GaussianRationalMetric (distanceBounded bounded subst_distanceBounded subst_bounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalReciprocal (bound_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def errorBody : PTm 2 := fstT (var 1)
private def radiusBody : PTm 2 := sndT (var 1)

private def uniformBudget (A R k : PTm n) : PTm n :=
  chainBudget errorBody radiusBody k (pairT A R)

ipra_subst uniformBudget

private theorem read_error (A R k : PTm n) :
    Γ ⊢[PRAAx] inst2 errorBody k (pairT A R) ≐ A := by
  simpa only [errorBody,inst2,subst_fstT,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero] using
    fst_pair (Γ := Γ) A R

private theorem read_radius (A R k : PTm n) :
    Γ ⊢[PRAAx] inst2 radiusBody k (pairT A R) ≐ R := by
  simpa only [radiusBody,inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero] using
    snd_pair (Γ := Γ) A R

private theorem uniform_budget_step (A R k : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (ih : Γ ⊢[PRAAx] le (uniformBudget A R k) (k*A*pw R k)) :
    Γ ⊢[PRAAx] le (uniformBudget A R (succ k)) (succ k*A*pw R (succ k)) := by
  have step : Γ ⊢[PRAAx] uniformBudget A R (succ k) ≐ A+R*uniformBudget A R k :=
    (budget_succ errorBody radiusBody k (pairT A R)).eqTrans
      (congrAdd (read_error A R k) (congrMul (read_radius A R k) (.eqRefl _)))
  have pay : Γ ⊢[PRAAx] le A (A*pw R (succ k)) :=
    le_congr (Common.mul_one_right A) (.eqRefl _) (mul_le_mul_left A (pw_one_le hR (succ k)))
  have same : Γ ⊢[PRAAx] A*pw R (succ k)+R*(k*A*pw R k) ≐ succ k*A*pw R (succ k) := by
    have p := natEq (pw_succ (Γ := Γ) R k)
    apply deriveNat
    ipra_simps
    rw [p]
    ring
  exact le_congr step.eqSymm same (Common.add_le_add pay (mul_le_mul_left R ih))

private theorem uniform_budget_le (A R N : PTm n) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] le (uniformBudget A R N) (N*A*pw R N) := by
  let As := Syn.shift A
  let Rs := Syn.shift R
  let P := le (uniformBudget As Rs (var 0)) (var 0*As*pw Rs (var 0))
  have atBound : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N (P := P) (le_QF _ _) ?_ ?_
    · ipra_ind_simp [P,As,Rs,subst_le,subst_uniformBudget,pw,subst_ap2,Syn.subst_inst_shift]
      exact le_congr (budget_zero errorBody radiusBody (pairT A R)).eqSymm
        (by ipra_ring : Γ ⊢[PRAAx] zero ≐ zero*A*pw R zero) (le_refl zero)
    · ipra_ind_simp [P,As,Rs,subst_le,subst_uniformBudget,pw,subst_ap2,subst_repl_shift]
      have hRs : Γ.map Fm.shift ⊢[PRAAx] le one Rs := by
        simpa [Rs,Fm.shift,Syn.shift] using hR.shift
      exact .impI (uniform_budget_step As Rs (var 0) hRs.wk.wk Prf.hyp1)
  ipra_simpa_inst [P,As,Rs,subst_le,subst_uniformBudget,PTm.subst_mul,pw,subst_ap2] using atBound

/-- All sampled edges have error at most A/D and factor radius at most R. -/
def uniformEdges (X E : PTm 2) (N x y A R D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    distanceBounded (inst2 X (succ (var 0)) (Syn.shift x))
      (qmul (inst2 X (var 0) (Syn.shift x)) (inst2 E (var 0) (Syn.shift y)))
      (Syn.shift A) (Syn.shift D) ⋏
    bounded (inst2 E (var 0) (Syn.shift y)) (Syn.shift R) one)

ipra_subst uniformEdges [Syn.subst_shift,Syn.shift_subst,one]

set_option maxHeartbeats 130000 in
/-- Compose sampled edges using a uniform error and radius. -/
theorem product_chain_uniform (X E : PTm 2) (N x y A R D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] le one R)
    (hx : Γ ⊢[PRAAx] canonical (inst2 X zero x))
    (h : Γ ⊢[PRAAx] uniformEdges X E N x y A R D) :
    Γ ⊢[PRAAx] distanceBounded (inst2 X N x) (qmul (inst2 X zero x) (qprod E N y)) (N*A*pw R N) D := by
  have chain : Γ ⊢[PRAAx] edges X E errorBody radiusBody N x y (pairT A R) D := by
    refine .allI (.impI ?_)
    have opened := Prf.impE h.allOpen.wk Prf.hyp0
    have err := read_error (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift)
      (Syn.shift A) (Syn.shift R) (var 0)
    have cap := read_radius (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift)
      (Syn.shift A) (Syn.shift R) (var 0)
    rw [show Syn.shift (pairT A R) = pairT (Syn.shift A) (Syn.shift R) from subst_pairT _ A R]
    exact .andI
      (distance_congr (.eqRefl _) (.eqRefl _) err.eqSymm (.eqRefl _) opened.andE₁)
      (bound_congr (.eqRefl _) cap.eqSymm (.eqRefl _) opened.andE₂)
  exact distance_radius_mono_same hd (uniform_budget_le A R N hR)
    (product_chain X E errorBody radiusBody N x y (pairT A R) D hd hx chain)

end LeanProofs.IPRA.Analysis.GaussianRationalProductChain
