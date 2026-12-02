import ConciseIPRA.Interpretation
import IPRADerivations.Core.Monus
import IPRADerivations.AnalyticNumberTheory.Riemann.Hypotheses
import IPRADerivations.AnalyticNumberTheory.Riemann.RHCounterexamples

/-! Imported from the packet `analytic-number-theory/riemann_ipra_formalization_2026-11-20`,
`CountdownTests.lean`: the namespace is placed under `LeanProofs.IPRA.AnalyticNumberTheory.Riemann`, the imports
are rewritten to the library, and axioms are audited in `Checks/Axioms.lean`. -/

/-! One-bit observations of the magnitude of a failed packet. Object iPRA,
with explicit derivations using only quantifier-free induction. -/
namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.CountdownTests
open LeanProofs.ConciseIPRA LeanProofs.IPRA Syn
open scoped Fm
open PTm (app zero succ)
variable {n m k : Nat} {Γ : List (Fm PTm n)}

def predT (x : PTm n) : PTm n := app PacketLanguage.predR (fun _ => x)
def drop (j x : PTm n) : PTm n := app PacketLanguage.reversedSub (Fin.cases j (fun _ => x))
private abbrev one : PTm n := succ zero

private theorem predT_eq_pred (x : PTm n) : predT x = LeanProofs.IPRA.PTm.pred x :=
  congrArg (app _) (funext (Fin.cases rfl fun i => i.elim0))

theorem drop_eq_monus (j x : PTm n) : drop j x = LeanProofs.IPRA.PTm.monus x j := by
  have args : (fun _ : Fin 1 => PR.proj (1 : Fin 3)) = ![PR.proj 1] :=
    funext (Fin.cases rfl fun i => i.elim0)
  have code : PacketLanguage.reversedSub = Sym.rsub :=
    congrArg (fun f : Fin 1 → PR 3 => PR.prec (.proj 0) (.comp PacketLanguage.predR f)) args
  unfold drop LeanProofs.IPRA.PTm.monus
  rw [code]
  exact congrArg (app _) (funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))

@[simp] private theorem substPred (σ : Fin n → PTm m) (x : PTm n) :
    subst σ (predT x) = predT (subst σ x) := rfl

@[simp] theorem substDrop (σ : Fin n → PTm m) (j x : PTm n) :
    subst σ (drop j x) = drop (subst σ j) (subst σ x) := by
  apply congrArg (app _)
  exact funext (Fin.cases rfl fun _ => rfl)

private theorem congrDrop {j k x y : PTm n} (h : Prf PRAAx Γ (j ≐ k)) (p : Prf PRAAx Γ (x ≐ y)) :
    Prf PRAAx Γ (drop j x ≐ drop k y) := congrApp _ (Fin.cases h (fun _ => p))

theorem drop0 (x : PTm n) : Prf PRAAx Γ (drop zero x ≐ x) := by
  rw [drop_eq_monus]
  exact monus_zero x

theorem drop_at_zero (j : PTm n) : Prf PRAAx Γ (drop j zero ≐ zero) := by
  rw [drop_eq_monus]
  exact zero_monus j

theorem cancel_step (j x : PTm n) :
    Prf PRAAx Γ (drop (succ j) (succ x) ≐ drop j x) := by
  simpa only [drop_eq_monus] using succ_monus_succ (Γ := Γ) x j

private theorem last_tick (j : PTm n) : Prf PRAAx Γ (drop j (succ j) ≐ one) := by
  rw [drop_eq_monus]
  have sum : Prf PRAAx Γ (one+j ≐ succ j) := (succ_add _ _).eqTrans (congrSucc (zero_add j))
  exact (congrMonus sum.eqSymm (.eqRefl _)).eqTrans (add_monus one j)

private theorem split_size (x : PTm n) :
    Prf PRAAx Γ ((x ≐ zero) ⋎ (drop (predT x) x ≐ one)) := by
  apply Prf.orE (zero_or_succ x)
  · exact Prf.orI₁ Prf.hyp0
  · apply Prf.orI₂
    rw [predT_eq_pred]
    exact (congrDrop (.eqRefl _) Prf.hyp0).eqTrans (last_tick _)

inductive Mode | atPredecessor | everyStep

def test : Mode → PTm n → Fm PTm n
  | .atPredecessor, x => drop (predT x) x ≐ zero
  | .everyStep, x => .all ((drop (var 0) (Syn.shift x) ≐ succ zero) ⟶ .bot)

theorem point (m : Mode) (x : PTm n) : Prf PRAAx [] (Fm.iff (x ≐ zero) (test m x)) := by
  cases m with
  | atPredecessor =>
    apply Prf.iffI
    · apply Prf.impI
      exact Prf.eqTrans (congrDrop (Prf.eqRefl _) Prf.hyp0) (drop_at_zero _)
    · apply Prf.impI
      apply Prf.orE (split_size x)
      · exact Prf.hyp0
      · exact Prf.botE _ (Prf.impE (PRA.succNeZero zero) (Prf.eqTrans (Prf.eqSymm Prf.hyp0) Prf.hyp1))
  | everyStep =>
    apply Prf.iffI
    · apply Prf.impI
      apply Prf.allI
      apply Prf.impI
      have hz : Prf PRAAx [(x ≐ zero).shift] (Syn.shift x ≐ zero) := by
        simpa [Fm.shift,Syn.shift] using (Prf.hyp0 (Ax := PRAAx) (Γ := []) (φ := x ≐ zero)).shift
      have clean := Prf.eqTrans (congrDrop (Prf.eqRefl (var 0)) hz) (drop_at_zero _)
      exact Prf.impE (PRA.succNeZero zero) (Prf.eqTrans (Prf.eqSymm Prf.hyp0) clean.wk)
    · apply Prf.impI
      have hnot := Prf.allE (predT x) (Prf.hyp0 (Ax := PRAAx) (Γ := []) (φ := test .everyStep x))
      have hn : Prf PRAAx [test .everyStep x] ((drop (predT x) x ≐ one) ⟶ .bot) := by
        simpa [test] using hnot
      apply Prf.orE (split_size x)
      · exact Prf.hyp0
      · exact Prf.botE _ (Prf.impE hn.wk Prf.hyp0)

/-- Transform every terminal zero test in a universal block. -/
def transform (m : Mode) : {q : Nat} → Fm PTm q → Fm PTm q
  | _, .all A => .all (transform m A)
  | _, .eq z _ => test m z
  | _, A => A

theorem equivalence (m : Mode) {A : Fm PTm n} (ha : RHCounterexamples.UniversalZero A) :
    Prf PRAAx [] (Fm.iff A (transform m A)) := by
  induction ha with
  | matrix z => exact point m z
  | binder _ ih => exact Prf.iffAll ih

theorem rh (m : Mode) : Prf PRAAx [] (Fm.iff RiemannIPRA.RH (transform m RiemannIPRA.RH)) :=
  equivalence m (.binder (.matrix _))
theorem grh (m : Mode) : Prf PRAAx [] (Fm.iff RiemannIPRA.GRH (transform m RiemannIPRA.GRH)) :=
  equivalence m (.binder (.binder (.matrix _)))
theorem erh (m : Mode) : Prf PRAAx [] (Fm.iff RiemannIPRA.ERH (transform m RiemannIPRA.ERH)) :=
  equivalence m (.binder (.binder (.binder (.binder (.binder (.matrix _))))))

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.CountdownTests
