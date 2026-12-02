import IPRADerivations.Core.Monus

/-! The conditional used by finite packet tests and their witness searches.
Its branch equations and zero/successor case rule are object-level derivations. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ZeroTest

open LeanProofs.ConciseIPRA Syn
open PTm (app zero succ)
open scoped Fm

variable {n m : Nat} {Γ : List (Fm PTm n)}

/-- Choose the first result on a zero test and the second on a nonzero test. -/
def select : PR 3 := .prec (.proj 0) (.proj 3)

def args {α : Type} (t a b : α) : Fin 3 → α :=
  Fin.cases t (Fin.cases a (fun _ => b))

def selectAt (t a b : PTm n) : PTm n := app select (args t a b)

@[simp] theorem subst_selectAt (σ : Fin n → PTm m) (t a b : PTm n) :
    subst σ (selectAt t a b) = selectAt (subst σ t) (subst σ a) (subst σ b) := by
  apply congrArg (app _)
  exact funext (Fin.cases rfl fun i => Fin.cases rfl (fun _ => rfl) i)

/-- Read a composed zero test from readings of its three inputs. -/
theorem select_comp {k : Nat} (f g h : PR k) (xs : Fin k → PTm n) {t a b : PTm n}
    (ht : Prf PRAAx Γ (app f xs ≐ t)) (ha : Prf PRAAx Γ (app g xs ≐ a)) (hb : Prf PRAAx Γ (app h xs ≐ b)) :
    Prf PRAAx Γ (app (.comp select (args f g h)) xs ≐ selectAt t a b) :=
  (PRA.comp _ _ xs).eqTrans (congrApp select (Fin.cases ht (fun i => Fin.cases ha (fun _ => hb) i)))

theorem selectAt_zero (a b : PTm n) : Prf PRAAx Γ (selectAt zero a b ≐ a) :=
  (PRA.precZero _ _ (Fin.cases a fun _ => b)).eqTrans (PRA.proj 0 _)

theorem selectAt_succ (t a b : PTm n) : Prf PRAAx Γ (selectAt (succ t) a b ≐ b) :=
  (PRA.precSucc _ _ t (Fin.cases a fun _ => b)).eqTrans (PRA.proj 3 _)

private theorem selectAt_congr (a b : PTm n) {t u : PTm n} (h : Prf PRAAx Γ (t ≐ u)) :
    Prf PRAAx Γ (selectAt t a b ≐ selectAt u a b) :=
  congrApp select (Fin.cases h fun _ => Prf.eqRefl _)

theorem selectAt_of_eq_zero (a b : PTm n) {t : PTm n} (h : Prf PRAAx Γ (t ≐ zero)) :
    Prf PRAAx Γ (selectAt t a b ≐ a) :=
  (selectAt_congr a b h).eqTrans (selectAt_zero a b)

theorem selectAt_of_eq_succ (a b : PTm n) {t u : PTm n} (h : Prf PRAAx Γ (t ≐ succ u)) :
    Prf PRAAx Γ (selectAt t a b ≐ b) :=
  (selectAt_congr a b h).eqTrans (selectAt_succ u a b)

theorem selectAt_of_ne_zero (a b : PTm n) {t : PTm n}
    (h : Prf PRAAx Γ ((t ≐ zero) ⟶ Fm.bot)) : Prf PRAAx Γ (selectAt t a b ≐ b) :=
  Prf.orE (zero_or_succ t) (Prf.botE _ (Prf.impE h.wk Prf.hyp0))
    (selectAt_of_eq_succ a b Prf.hyp0)

/-- Instantiate an open formula by distinguishing zero from the successor
of the predecessor, using equality substitution in each branch. -/
theorem byCases (P : Fm PTm (n+1)) (t : PTm n)
    (hzero : Prf PRAAx Γ (P.subst (Syn.inst zero)))
    (hsucc : ∀ u, Prf PRAAx Γ (P.subst (Syn.inst (succ u)))) :
    Prf PRAAx Γ (P.subst (Syn.inst t)) :=
  Prf.orE (zero_or_succ t)
    (Prf.eqSubst1 P Prf.hyp0.eqSymm hzero.wk)
    (Prf.eqSubst1 P Prf.hyp0.eqSymm (hsucc _).wk)

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ZeroTest
