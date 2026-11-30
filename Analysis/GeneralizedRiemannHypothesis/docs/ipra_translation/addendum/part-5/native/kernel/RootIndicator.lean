import PowerCriterion
import CountBudget
namespace GRHPort.RootIndicator
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)
open GRHPort.Scan GRHPort.Division GRHPort.VariableWord GRHPort.LinearWitness GRHPort.FactorEquivalence GRHPort.PowerCriterion
open scoped Fm
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
variable {n : Nat} {Γ : List (Fm PTm n)}
private abbrev one : PTm n := num 1
private abbrev p (s : PTm n) := succ (succ s)
abbrev rootBit (s a h : PTm n) := eqb (residuePower s a (succ h)) one
private abbrev f : PR 3 := PTm.toPR (rootBit (Syn.var 1) (Syn.var 0) (Syn.var 2))
abbrev indicatorSum (L s h : PTm n) := sumPrefix f L (pair s h)
private abbrev old (L s h : PTm n) := wordSum (program _ strippedBody) L (p s) (succ h) (succ s)

private theorem rowOld (s a h : PTm n) : Prf PRAAx Γ
    (terms strippedBody (push a (params (p s) (succ h) (succ s))) ≐ app divides (args s a h)) := by
  refine (PRA.comp divides _ _).eqTrans (congrApp divides ?_)
  intro i; rcases ((by decide : ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) i) with e|e|e|e|e <;> subst i <;>
    first | exact PRA.proj _ _ | exact numRead 1 _
private theorem sub3 {m : Nat} (σ : Env n m) (g : PR 3) (a b c : PTm n) :
    Syn.subst σ (app g (three a b c)) = app g (three (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ c)) := by
  change app _ _ = app _ _; congr 1; funext j
  rcases ((by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j) with e|e|e <;> subst j <;> rfl
private theorem sub2 {m : Nat} (σ : Env n m) (g : PR 2) (a b : PTm n) :
    Syn.subst σ (app g (pair a b)) = app g (pair (Syn.subst σ a) (Syn.subst σ b)) := by
  change app _ _ = app _ _; congr 1; funext j
  rcases (show j=0 ∨ j=1 by omega) with e|e <;> subst j <;> rfl
private theorem newRow (s a h : PTm n) : Prf PRAAx Γ (app f (push a (pair s h)) ≐ rootBit s a h) := by
  let x : Env 3 n := three a s h
  change Prf PRAAx Γ (app (PTm.toPR (rootBit (Syn.var 1) (Syn.var 0) (Syn.var 2))) x ≐ rootBit s a h)
  have box : Syn.subst x (rootBit (Syn.var 1) (Syn.var 0) (Syn.var 2)) = rootBit s a h := by
    simp only [rootBit,eqb,LeanProofs.IPRA.one,one,residuePower,minusResidue,base,power,GRHPort.Division.R,Q,PTm.subst_num,PTm.subst_monus,PTm.subst_mul,PTm.subst_succ,PTm.subst_add,
      PTm.subst_zero,sub2,Syn.subst_var]
    rfl
  exact box ▸ toPR_eq _ x
/-- The literal linear-divisor bit is the modular-root indicator at each bounded row. -/
theorem indicatorRow (s a h : PTm n) (sm : Prf PRAAx Γ (le (succ a) (p s))) :
    Prf PRAAx Γ (app divides (args s a h) ≐ rootBit s a h) := by
  let d := app divides (args s a h)
  have equiv := divisorPowerEquivalence s a h sm
  refine .orE (lt_or_eq_of_le (dividesBit (args s a h))) ?_ ?_
  · let Δ := LeanProofs.IPRA.lt d one :: Γ
    have z : Prf PRAAx Δ (d ≐ zero) :=
      (monus_zero _).eqSymm.eqTrans ((succ_monus_succ _ _).eqSymm.eqTrans Prf.hyp0)
    have no : Prf PRAAx Δ (neg (residuePower s a (succ h) ≐ one)) :=
      .impI (succ_ne_zero (((Prf.impE equiv.andE₂.wk.wk Prf.hyp0).eqSymm).eqTrans z.wk))
    exact z.eqTrans (eqb_of_ne no).eqSymm
  · have pass : Prf PRAAx ((d ≐ one)::Γ) (d ≐ one) := Prf.hyp0
    exact pass.eqTrans (eqb_of_eq (.impE equiv.andE₁.wk pass)).eqSymm

private theorem subOld {m : Nat} (σ : Env n m) (j s h : PTm n) :
    Syn.subst σ (old j s h) = old (Syn.subst σ j) (Syn.subst σ s) (Syn.subst σ h) := by
  change app _ _ = app _ _; congr 1; funext i
  rcases ((by decide : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5) i) with e|e|e|e|e|e <;>
    subst i <;> first | rfl | exact PTm.subst_zero _ | exact PTm.subst_num _ _ | exact PTm.subst_succ _ _ |
      change Syn.subst σ (succ (succ s)) = succ (succ (Syn.subst σ s)); simp
private theorem subSum {m : Nat} (σ : Env n m) (j s h : PTm n) :
    Syn.subst σ (indicatorSum j s h) = indicatorSum (Syn.subst σ j) (Syn.subst σ s) (Syn.subst σ h) :=
  sub3 σ _ _ _ _
private abbrev Inv : Fm PTm 3 := le (Syn.var 0) (p (Syn.var 1)) ⟶
  old (Syn.var 0) (Syn.var 1) (Syn.var 2) ≐ indicatorSum (Syn.var 0) (Syn.var 1) (Syn.var 2)
private theorem prefixEqual (j s h : PTm n) (sm : Prf PRAAx Γ (le j (p s))) :
    Prf PRAAx Γ (old j s h ≐ indicatorSum j s h) := by
  have all : Prf PRAAx [] Inv := by
    apply LeanProofs.IPRA.ind Inv (show Inv.QF from ⟨trivial,trivial⟩)
    · simp only [Inv,p,le,Fm.subst_imp,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,subSum,subOld,Syn.subst_var,Syn.inst_zero,Syn.inst_one,inst_two]
      exact .impI ((sumZero _ _).eqTrans (sumZero _ _).eqSymm)
    · simp only [Inv,p,le,Fm.subst_imp,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,subSum,subOld,Syn.subst_var,Syn.repl_zero,repl_one,repl_two]
      apply Prf.impI
      let i : PTm 3 := Syn.var 0
      let u : PTm 3 := Syn.var 1
      let v : PTm 3 := Syn.var 2
      let Δ := le (succ i) (p u) :: [Inv]
      have bd : Prf PRAAx Δ (le (succ i) (p u)) := Prf.hyp0
      have ih : Prf PRAAx Δ (old i u v ≐ indicatorSum i u v) := .impE Prf.hyp1 (le_trans (le_succ_self _) bd)
      exact (sumNext _ _ _).eqTrans ((congrAdd ih ((rowOld _ _ _).eqTrans ((indicatorRow _ _ _ bd).eqTrans
        (newRow _ _ _).eqSymm))).eqTrans (sumNext _ _ _).eqSymm)
  have out := LeanProofs.IPRA.inst (Γ := Γ) all (three j s h)
  simp only [Inv,p,le,Fm.subst_imp,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,subSum,subOld,Syn.subst_var] at out
  exact .impE out sm

/-- Every first-power packet is an exact bounded sum of the geometric root
indicators for every base at least two, including composite bases. -/
theorem cycloFirstRootSum (s h : PTm n) : Prf PRAAx Γ
    (app rootDegree (six (succ h) zero zero one (p s) one) ≐ indicatorSum (p s) s h) :=
  (cycloFirst s h).eqTrans (prefixEqual _ _ _ (le_refl _))
#print axioms indicatorRow
#print axioms cycloFirstRootSum
end GRHPort.RootIndicator
