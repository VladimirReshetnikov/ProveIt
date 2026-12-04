import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.PolyStep

/-!
# GRH in iPRA, step 19: long division modulo `p` reduces the degree

Iterates the step of `GRH/Arithmetic/Polynomials/PolyStep`. For a monic divisor `(d, D)` and a word `A` with `N = d + K`
coefficients, the remainder after `u` steps is

    R_0 = A,    R_{u+1} = step(p, d + K, d, D, R_u, s_u, coef(R_u, s_u + d)),    s_u = K ∸ (u + 1),

a primitive recursion (`divF`, the library's `recDef`). Step `u` clears the coefficient at
`t_u = s_u + d`, counting down from `d + K − 1` to `d`. The degree part of the division theorem is
proved here (`rem_high_zero`): after `u ≤ K` steps, every coefficient `j` with `d + (K ∸ u) ≤ j < d + K`
is `0`. After `K` steps the remainder has degree below `d` (`rem_final_zero`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

theorem casesSeven (i : Fin 7) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega

theorem subst_seven {m : Nat} (σ : Fin k → PTm m) (f : PR 7) (a b c d e g h : PTm k) :
    Syn.subst σ (app f (seven a b c d e g h)) =
      app f (seven (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ c) (Syn.subst σ d)
        (Syn.subst σ e) (Syn.subst σ g) (Syn.subst σ h)) := by
  rw [ConciseIPRA.PTm.subst_app]
  congr 1
  funext i
  rcases casesSeven i with h | h | h | h | h | h | h <;> subst i <;> rfl

/-! ## The recursion -/

/-- The step term. Variables: `0 = u`, `1 = R`, then `p, d, K, D, A`. -/
abbrev divStepTm : PTm 7 :=
  stepTm (var 2) (var 3 + var 4) (var 3) (var 5) (var 1) (monus (var 4) (succ (var 0)))
    (coef (var 2) (var 1) (monus (var 4) (succ (var 0)) + var 3))

/-- `R_u` as a primitive recursive symbol in `u, p, d, K, D, A`. -/
def divF : PR 6 := recDef (var 4) divStepTm

/-- The remainder after `u` steps. -/
abbrev remAt (p d K D A u : PTm k) : PTm k := app divF (Fin.cases u (five p d K D A))

/-- Substitution passes into the arguments of `remAt`. -/
theorem subst_remAt {m : Nat} (σ : Fin k → PTm m) (p d K D A u : PTm k) :
    Syn.subst σ (remAt p d K D A u) =
      remAt (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ K) (Syn.subst σ D) (Syn.subst σ A) (Syn.subst σ u) := by
  show Syn.subst σ (app divF _) = app divF _
  rw [ConciseIPRA.PTm.subst_app]
  congr 1
  funext i
  refine Fin.cases rfl (fun i => ?_) i
  rcases casesFive i with h | h | h | h | h <;> subst i <;> rfl

theorem remAt_zero (p d K D A : PTm k) : Γ ⊢[PRAAx] remAt p d K D A zero ≐ A :=
  rec_zero (var 4) divStepTm (five p d K D A)

theorem remAt_succ (p d K D A u : PTm k) :
    Γ ⊢[PRAAx] remAt p d K D A (succ u) ≐
      stepTm p (d + K) d D (remAt p d K D A u) (monus K (succ u))
        (coef p (remAt p d K D A u) (monus K (succ u) + d)) := by
  have h := rec_succ (Γ := Γ) (var 4 : PTm 5) divStepTm u (five p d K D A)
  simp only [divStepTm, stepTm, coef, rem, quo, pw, subst_seven, subst_ap2, PTm.subst_add,
    PTm.subst_monus, ConciseIPRA.PTm.subst_succ, Syn.subst_var] at h
  exact h

/-- The remainder is a word below `p^{d+K}` after at least one step. -/
theorem remAt_succ_lt (p d K D A u : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) :
    Γ ⊢[PRAAx] lt (remAt p d K D A (succ u)) (pw p (d + K)) :=
  lt_congr (remAt_succ p d K D A u).eqSymm (.eqRefl _) (step_lt _ _ _ _ _ _ _ hp)

/-- `stepVal` is a congruence in the index. -/
theorem stepVal_congr (p d D R s c : PTm k) {j j' : PTm k} (hj : Γ ⊢[PRAAx] j ≐ j') :
    Γ ⊢[PRAAx] stepVal p d D R s c j ≐ stepVal p d D R s c j' := by
  have hX : Γ ⊢[PRAAx]
      pmod (ap2 quotientR R (pw p j)) p + monus p c * leBit s j *
          app PacketPolynomial.monicAt (four p d D (monus j s)) ≐
        pmod (ap2 quotientR R (pw p j')) p + monus p c * leBit s j' *
          app PacketPolynomial.monicAt (four p d D (monus j' s)) := by
    refine congrAdd (pmod_congr (congrAp2 quotientR (.eqRefl _) (congrAp2 powF hj (.eqRefl _)))
      (.eqRefl _)) (congrMul (congrMul (.eqRefl _) (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) hj)))
      (congrApp _ ?_))
    intro i; rcases casesFour i with h | h | h | h <;> subst i
    · exact .eqRefl _
    · exact .eqRefl _
    · exact .eqRefl _
    · exact congrMonus hj (.eqRefl _)
  exact pmod_congr hX (.eqRefl _)

/-! ## The degree descends -/

/-- After `u ≤ K` steps, the coefficients from `d + (K ∸ u)` up to `d + K − 1` are `0`. -/
theorem rem_high_zero (p d K D A : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) {u j : PTm k}
    (hu : Γ ⊢[PRAAx] le u K) (hj₁ : Γ ⊢[PRAAx] le (d + monus K u) j) (hj₂ : Γ ⊢[PRAAx] lt j (d + K)) :
    Γ ⊢[PRAAx] coef p (remAt p d K D A u) j ≐ zero := by
  let sh : PTm k → PTm (k + 1) := Syn.shift
  let R : PTm (k + 1) → PTm (k + 1) := fun v => remAt (sh p) (sh d) (sh K) (sh D) (sh A) v
  let P : Fm PTm (k + 1) :=
    le (sh d + monus (sh K) (var 0)) (sh j) ⟶ (lt (sh j) (sh d + sh K) ⟶ coef (sh p) (R (var 0)) (sh j) ≐ zero)
  have hps : Γ.map Fm.shift ⊢[PRAAx] le (succ zero) (sh p) := Order.shift_one_le hp
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, R, sh, subst_remAt, coef, rem, quo, pw, Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt,
      subst_ap2, ConciseIPRA.PTm.subst_zero, PTm.subst_add, PTm.subst_monus, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift]
    refine .impI (.impI ?_)
    -- `d + K ≤ j < d + K` is impossible.
    have h1 : (lt j (d + K) :: le (d + monus K zero) j :: Γ) ⊢[PRAAx] le (d + K) j :=
      le_congr (congrAdd (.eqRefl _) (monus_zero K)) (.eqRefl _) Prf.hyp1
    exact le_lt_absurd _ h1 Prf.hyp0
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift K) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, R, sh, subst_remAt, coef, rem, quo, pw, Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt,
      subst_ap2, ConciseIPRA.PTm.subst_zero, PTm.subst_add, PTm.subst_monus, ConciseIPRA.PTm.subst_succ,
      Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI (.impI (.impI ?_))
    let Δ : List (Fm PTm (k + 1)) :=
      lt (sh j) (sh d + sh K) :: le (sh d + monus (sh K) (succ (var 0))) (sh j) ::
        lt (var 0) (sh K) :: P :: Γ.map Fm.shift
    have hjN : Δ ⊢[PRAAx] lt (sh j) (sh d + sh K) := Prf.hyp0
    have hjlo : Δ ⊢[PRAAx] le (sh d + monus (sh K) (succ (var 0))) (sh j) := Prf.hyp1
    have huK : Δ ⊢[PRAAx] lt (var 0) (sh K) := hyp2
    have ih : Δ ⊢[PRAAx] P := .hyp (by simp [Δ])
    have hpΔ : Δ ⊢[PRAAx] le (succ zero) (sh p) := hps.wk.wk.wk.wk
    -- `R_{u+1}` and its coefficient at `j`.
    have eR := remAt_succ (Γ := Δ) (sh p) (sh d) (sh K) (sh D) (sh A) (var 0)
    have ec := (coef_congr (.eqRefl _) eR (.eqRefl (sh j))).eqTrans (step_coef _ _ _ _ _ _ _ hpΔ hjN)
    let s : PTm (k + 1) := monus (sh K) (succ (var 0))
    have hsd : Δ ⊢[PRAAx] le (s + sh d) (sh j) := le_congr (add_comm _ _) (.eqRefl _) hjlo
    refine ec.eqTrans ?_
    refine .orE (lt_or_eq_of_le hsd) ?_ ?_
    · -- `j` above the cleared index: the coefficient is the old one, and it was already `0`.
      have hlt : (lt (s + sh d) (sh j) :: Δ) ⊢[PRAAx] lt (s + sh d) (sh j) := Prf.hyp0
      refine (step_above _ _ _ _ _ _ hpΔ.wk hlt).eqTrans ?_
      -- `d + (K ∸ u) = d + s + 1 ≤ j`.
      have hsu : (lt (s + sh d) (sh j) :: Δ) ⊢[PRAAx] monus (sh K) (var 0) ≐ succ s :=
        Common.monus_succ_of_lt huK.wk
      have hle : (lt (s + sh d) (sh j) :: Δ) ⊢[PRAAx] le (sh d + monus (sh K) (var 0)) (sh j) :=
        le_congr ((congrAdd (.eqRefl _) hsu).eqTrans (by ipra_ring)).eqSymm (.eqRefl _) hlt
      exact .impE (.impE ih.wk hle) hjN.wk
    · -- `j` is the cleared index.
      have he : ((s + sh d ≐ sh j) :: Δ) ⊢[PRAAx] s + sh d ≐ sh j := Prf.hyp0
      have ht := step_top (Γ := (s + sh d ≐ sh j) :: Δ) (sh p) (sh d) (sh D)
        (remAt (sh p) (sh d) (sh K) (sh D) (sh A) (var 0)) s hpΔ.wk
      exact (stepVal_congr _ _ _ _ _ _ he.eqSymm).eqTrans ht
  have h := qfIndAtMost (P := P) hu ⟨trivial, trivial, trivial⟩ base step
  simp only [P, R, sh, subst_remAt, coef, rem, quo, pw, Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt,
    subst_ap2, ConciseIPRA.PTm.subst_zero, PTm.subst_add, PTm.subst_monus, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at h
  exact .impE (.impE h hj₁) hj₂

/-- After `K` steps every coefficient from `d` to `d + K − 1` is `0`. -/
theorem rem_final_zero (p d K D A : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) {j : PTm k}
    (hj₁ : Γ ⊢[PRAAx] le d j) (hj₂ : Γ ⊢[PRAAx] lt j (d + K)) :
    Γ ⊢[PRAAx] coef p (remAt p d K D A K) j ≐ zero :=
  rem_high_zero p d K D A hp (le_refl K)
    (le_congr ((add_zero d).eqSymm.eqTrans (congrAdd (.eqRefl _) (monus_self K).eqSymm)) (.eqRefl _) hj₁) hj₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
