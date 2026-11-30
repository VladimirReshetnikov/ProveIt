import Backward
namespace GRHPort.Descent
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)
open GRHPort.Scan GRHPort.Division GRHPort.Horner GRHPort.RadixWitness GRHPort.VariableWord GRHPort.LinearWitness GRHPort.Backward
open scoped Fm
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
variable {n : Nat} {Γ : List (Fm PTm n)}
private abbrev one : PTm n := num 1
abbrev inputs (s a h b : PTm n) := six (base s) one a h b (succ s)
abbrev accept (s a h b : PTm n) := app productEquals (inputs s a h b) ≐ one
abbrev row : E ("j"::pc) := eqB (modE (sumTo "i" (v "j"+1) summand) (v "p"))
    (call monicAt [v "p",v "e"+v "h",v "w",v "j"])
abbrev getRow (s a h b j : PTm n) := terms row (push j (inputs s a h b))
abbrev HRow := ∀ {m : Nat} {Δ : List (Fm PTm m)} (s a h b j : PTm m),
    Prf PRAAx Δ (accept s a h b) → Prf PRAAx Δ (le j (succ h)) →
    Prf PRAAx Δ (app clipR (fun _ => getRow s a h b j) ≐ (num 1))

private theorem cg4 {n : Nat} {Γ : List (Fm PTm n)} {ctx : List String} {x : Env ctx.length n}
  (f : PR 4) {a b c d : E ctx} {A B C D : PTm n}
  (ha : reads (Γ := Γ) a x A) (hb : reads (Γ := Γ) b x B) (hc : reads (Γ := Γ) c x C) (hd : reads (Γ := Γ) d x D) :
    reads (Γ := Γ) (call f [a,b,c,d]) x (app f (env4 A B C D)) := by
  refine (PRA.comp f _ _).eqTrans (congrApp f ?_); intro i
  rcases ((by decide : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3) i) with h|h|h|h <;> subst i <;> assumption
private theorem cz : Prf PRAAx Γ (app clipR (fun _ => (zero : PTm n)) ≐ zero) := by
  have e : (fun _ : Fin 1 => (zero : PTm n)) = push zero emp := by
    funext i
    have eq : i=0 := by omega
    subst i
    rfl
  rw [e]; exact PRA.precZero .zero _ Fin.elim0
private theorem reflBit {ctx : List String} {x : Env ctx.length n} {a b : E ctx} {A B : PTm n}
    (ha : reads (Γ := Γ) a x A) (hb : reads (Γ := Γ) b x B)
    (hit : Prf PRAAx Γ (app clipR (fun _ => terms (eqB a b) x) ≐ one)) : Prf PRAAx Γ (A ≐ B) := by
  apply le_antisymm
  · refine .orE (zero_or_succ (monus A B)) Prf.hyp0 ?_
    have bad := (exprMul (failLe ha.wk hb.wk (show Prf PRAAx ((monus A B ≐ succ (pred (monus A B)))::Γ) _ from Prf.hyp0)) (Prf.eqRefl (terms (leB b a) x))).eqTrans (zero_mul _)
    exact succ_ne_zero' _ (hit.wk.eqSymm.eqTrans ((congrApp clipR (fun _ => bad)).eqTrans cz))
  · refine .orE (zero_or_succ (monus B A)) Prf.hyp0 ?_
    have bad := (exprMul (Prf.eqRefl (terms (leB a b) x)) (failLe hb.wk ha.wk (show Prf PRAAx ((monus B A ≐ succ (pred (monus B A)))::Γ) _ from Prf.hyp0))).eqTrans (mul_zero _)
    exact succ_ne_zero' _ (hit.wk.eqSymm.eqTrans ((congrApp clipR (fun _ => bad)).eqTrans cz))

private theorem sle {a b : PTm n} (h : Prf PRAAx Γ (le a b)) : Prf PRAAx Γ (le (succ a) (succ b)) := (succ_monus_succ _ _).eqTrans h
private theorem interior (selectRow : HRow) (s a h b j : PTm n) (sm : Prf PRAAx Γ (le (succ a) (base s)))
    (ok : Prf PRAAx Γ (accept s a h b)) (bound : Prf PRAAx Γ (le (succ j) h)) : Prf PRAAx Γ
    (R (a*C (base s) h b (succ j) + C (base s) h b j) (base s) ≐ zero) := by
  let x := push (succ j) (inputs s a h b)
  have hit := selectRow s a h b (succ j) ok (le_trans bound (le_succ_self _))
  apply reflBit _ _ hit
  · exact remainderRead (convolutionSuccessor _ _ _ _ _ _ sm) (PRA.proj 1 _)
  · exact (cg4 _ (PRA.proj 1 _) ((exprAdd (PRA.proj 2 _) (PRA.proj 4 _)).eqTrans ((succ_add _ _).eqTrans (congrSucc (zero_add _)))) (PRA.proj 6 _) (PRA.proj 0 _)).eqTrans (cycloInterior _ _ _ (sle bound))

private theorem constantRow (selectRow : HRow) (s a h b : PTm n) (sm : Prf PRAAx Γ (le (succ a) (base s)))
    (ok : Prf PRAAx Γ (accept s a h b)) :
    Prf PRAAx Γ (R (a*C (base s) h b zero) (base s) ≐ succ s) := by
  have hit := selectRow s a h b zero ok (zero_le _)
  apply reflBit _ _ hit
  · exact remainderRead (convolutionConstant _ _ _ _ _ sm) (PRA.proj 1 _)
  · exact (cg4 _ (PRA.proj 1 _) ((exprAdd (PRA.proj 2 _) (PRA.proj 4 _)).eqTrans ((succ_add _ _).eqTrans (congrSucc (zero_add _)))) (PRA.proj 6 _) (PRA.proj 0 _)).eqTrans (coefficientConstant _ _ _ (le_refl _))
private theorem subC {l : Nat} (σ : Env n l) (p h b j : PTm n) :
    Syn.subst σ (C p h b j) = C (Syn.subst σ p) (Syn.subst σ h) (Syn.subst σ b) (Syn.subst σ j) := by
  change app _ _ = app _ _; congr 1; funext i
  rcases ((by decide : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3) i) with e|e|e|e <;> subst i <;> rfl
private theorem subD {l : Nat} (σ : Env n l) (p a t : PTm n) :
    Syn.subst σ (D p a t) = D (Syn.subst σ p) (Syn.subst σ a) (Syn.subst σ t) := by
  change app _ _ = app _ _; congr 1; funext i
  rcases ((by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i) with e|e|e <;> subst i <;> rfl
private theorem subAcc {l : Nat} (σ : Env n l) (s a h b : PTm n) :
    Syn.subst σ (app productEquals (inputs s a h b)) = app productEquals (inputs (Syn.subst σ s) (Syn.subst σ a) (Syn.subst σ h) (Syn.subst σ b)) := by
  change app _ _ = app _ _; congr 1; funext i
  rcases ((by decide : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5) i) with e|e|e|e|e|e <;> subst i <;>
    first | rfl | exact PTm.subst_num _ _ | exact PTm.subst_succ _ _ | change Syn.subst σ (succ (succ s)) = succ (succ (Syn.subst σ s)); simp
private theorem cCong (p h b : PTm n) {i j : PTm n} (eq : Prf PRAAx Γ (i ≐ j)) : Prf PRAAx Γ (C p h b i ≐ C p h b j) := by
  apply congrApp; intro t; rcases ((by decide : ∀ t : Fin 4, t=0 ∨ t=1 ∨ t=2 ∨ t=3) t) with e|e|e|e <;> subst t <;> first | exact .eqRefl _ | exact eq
private abbrev cond (t s a h b : PTm n) := (le (succ a) (base s) ⋏ accept s a h b) ⋏ le t h
private abbrev body (t s a h b : PTm n) := cond t s a h b ⟶ (C (base s) h b (monus h t) ≐ D (base s) a t)
private abbrev I : Fm PTm 5 := body (Syn.var 0) (Syn.var 1) (Syn.var 2) (Syn.var 3) (Syn.var 4)

private theorem descent (selectRow : HRow) (t s a h b : PTm n) (prem : Prf PRAAx Γ (cond t s a h b)) :
    Prf PRAAx Γ (C (base s) h b (monus h t) ≐ D (base s) a t) := by
  have full : Prf PRAAx [] I := by
    apply LeanProofs.IPRA.ind I (show I.QF from ⟨⟨⟨trivial,trivial⟩,trivial⟩,trivial⟩)
    · simp only [I,body,cond,accept,base,le,Fm.subst_imp,Fm.subst_and,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,PTm.subst_num,subAcc,subC,subD,Syn.subst_var,Syn.inst_zero,Syn.inst_one,inst_two,inst_three,inst_four]
      exact .impI ((cCong _ _ _ (monus_zero _)).eqTrans ((coefficientLeading _ _ _).eqTrans (dZero _ _).eqSymm))
    · simp only [I,body,cond,accept,base,le,Fm.subst_imp,Fm.subst_and,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,PTm.subst_num,subAcc,subC,subD,Syn.subst_var,Syn.repl_zero,repl_one,repl_two,repl_three,repl_four]
      let t : PTm 5 := Syn.var 0
      let s : PTm 5 := Syn.var 1
      let a : PTm 5 := Syn.var 2
      let h : PTm 5 := Syn.var 3
      let b : PTm 5 := Syn.var 4
      let j := monus h (succ t)
      let Δ := cond (succ t) s a h b :: [I]
      have hyp : Prf PRAAx Δ (cond (succ t) s a h b) := Prf.hyp0
      have ht := hyp.andE₂
      have eq : Prf PRAAx Δ (h ≐ succ j+t) :=
        (eq_add_of_le ht).eqTrans ((add_comm _ _).eqTrans ((add_succ _ _).eqTrans (succ_add _ _).eqSymm))
      have md := (congrMonus eq (Prf.eqRefl t)).eqTrans (add_monus _ _)
      have inside : Prf PRAAx Δ (le (succ j) h) := le_of_eq_add eq
      have ih : Prf PRAAx Δ (C (base s) h b (monus h t) ≐ D (base s) a t) :=
        .impE Prf.hyp1 (.andI hyp.andE₁ (le_trans (le_succ_self _) ht))
      have bound := le_congr (congrSucc (coefficientBelow (Γ := Δ) (base s) h b j inside)).eqSymm (.eqRefl _)
        (euclidean _ (succ s)).andE₂
      exact .impI (forcedDigit s a h j t b bound ((cCong _ _ _ md).eqSymm.eqTrans ih)
        (interior selectRow s a h b j hyp.andE₁.andE₁ hyp.andE₁.andE₂ inside))
  have out := LeanProofs.IPRA.inst (Γ := Γ) full (five t s a h b)
  simp only [I,body,cond,accept,base,le,Fm.subst_imp,Fm.subst_and,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,PTm.subst_num,subAcc,subC,subD,Syn.subst_var] at out
  exact .impE out prem

theorem rootFromProduct (selectRow : HRow) (s a h b : PTm n) (sm : Prf PRAAx Γ (le (succ a) (base s))) (ok : Prf PRAAx Γ (accept s a h b)) :
    Prf PRAAx Γ (rootTest s a h) := by
  have terminal := (cCong _ _ _ (monus_self h)).eqSymm.eqTrans (descent selectRow h s a h b (.andI (.andI sm ok) (le_refl _)))
  exact (cgR (congrMul (Prf.eqRefl a) terminal) (Prf.eqRefl (base s))).eqSymm.eqTrans (constantRow selectRow s a h b sm ok)
#print axioms rootFromProduct
end GRHPort.Descent
