import RadixWitness
namespace GRHPort.RootOfUnity
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)
open GRHPort.Scan GRHPort.Division GRHPort.Horner GRHPort.RadixWitness
open scoped Fm
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
variable {n k : Nat} {Γ : List (Fm PTm n)} {ctx : List String} {x : Env ctx.length n}
private abbrev one : PTm n := num 1
private abbrev p (s : PTm n) := succ (succ s)
private abbrev env (s h : PTm n) := six (p s) one (succ s) h (repunit (p s) h) (succ s)
private abbrev row := eqB (modE (sumTo "i" (v "j"+1) summand) (v "p"))
    (call monicAt [v "p",v "e"+v "h",v "w",v "j"] : E ("j"::pc))
private abbrev rt (j s h : PTm n) := terms row (push j (env s h))
private theorem sle {a b : PTm n} (h : Prf PRAAx Γ (le a b)) : Prf PRAAx Γ (le (succ a) (succ b)) :=
  (succ_monus_succ _ _).eqTrans h
private theorem cg4 (f : PR 4) {a b c d : E ctx} {A B C D : PTm n}
    (ha : reads (Γ := Γ) a x A) (hb : reads (Γ := Γ) b x B) (hc : reads (Γ := Γ) c x C) (hd : reads (Γ := Γ) d x D) :
    reads (Γ := Γ) (call f [a,b,c,d]) x (app f (env4 A B C D)) := by
  refine (PRA.comp f _ _).eqTrans (congrApp f ?_); intro i
  rcases ((by decide : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3) i) with h|h|h|h <;> subst i <;> assumption

private theorem equal {a b : E ctx} {u : PTm n} (ha : reads (Γ := Γ) a x u) (hb : reads (Γ := Γ) b x u) :
    reads (Γ := Γ) (eqB a b) x one :=
  (exprMul (topLe ha hb (le_refl _)) (topLe hb ha (le_refl _))).eqTrans (one_mul _)
private theorem plus1 (h : PTm n) : Prf PRAAx Γ (one+h ≐ succ h) :=
  (succ_add _ _).eqTrans (congrSucc (zero_add _))
private theorem right1 (a : PTm n) : Prf PRAAx Γ (a*one ≐ a) := (mul_comm _ _).eqTrans (one_mul _)
private theorem remSelf (u : PTm n) : Prf PRAAx Γ (R (succ u) (succ u) ≐ zero) :=
  (divideWitness _ _ one zero ((one_mul _).eqSymm.eqTrans (add_zero _).eqSymm) (sle (zero_le _))).andE₂
private theorem remBelow {a b : PTm n} (sm : Prf PRAAx Γ (le (succ a) b)) : Prf PRAAx Γ (R a b ≐ a) :=
  (witness a b zero a ((zero_add _).eqSymm.eqTrans (congrAdd (zero_mul _).eqSymm (.eqRefl _))) sm).andE₂

private theorem constantRow (s h : PTm n) : Prf PRAAx Γ (rt zero s h ≐ one) := by
  apply equal (u := succ s)
  · apply Prf.eqTrans _ (remBelow (le_refl _))
    apply remainderRead _ (PRA.proj 1 _)
    exact (convolutionConstant _ _ _ _ _ (le_refl _)).eqTrans
      ((congrMul (.eqRefl _) (repunitCoefficient _ _ _ (zero_le _))).eqTrans (right1 _))
  · exact (cg4 _ (PRA.proj 1 _) ((exprAdd (PRA.proj 2 _) (PRA.proj 4 _)).eqTrans (plus1 _)) (PRA.proj 6 _) (PRA.proj 0 _)).eqTrans
      (coefficientConstant _ _ _ (le_refl _))

private theorem interiorRow (s h j : PTm n) (inside : Prf PRAAx Γ (le (succ j) h)) :
    Prf PRAAx Γ (rt (succ j) s h ≐ one) := by
  apply equal (u := zero)
  · apply Prf.eqTrans _ (remSelf (succ s))
    apply remainderRead _ (PRA.proj 1 _)
    refine (convolutionSuccessor _ _ _ _ _ _ (le_refl _)).eqTrans ?_
    exact (congrAdd ((congrMul (.eqRefl _) (repunitCoefficient _ _ _ inside)).eqTrans (right1 _))
      (repunitCoefficient _ _ _ (le_trans (le_succ_self _) inside))).eqTrans (succ_eq_add_one _).eqSymm
  · exact (cg4 _ (PRA.proj 1 _) ((exprAdd (PRA.proj 2 _) (PRA.proj 4 _)).eqTrans (plus1 _)) (PRA.proj 6 _) (PRA.proj 0 _)).eqTrans
      (cycloInterior _ _ _ (sle inside))

private theorem leadingRow (s h : PTm n) : Prf PRAAx Γ (rt (succ h) s h ≐ one) := by
  apply equal (u := one)
  · apply Prf.eqTrans _ (remBelow (sle (sle (zero_le s))))
    apply remainderRead _ (PRA.proj 1 _)
    exact (convolutionSuccessor _ _ _ _ _ _ (le_refl _)).eqTrans
      ((congrAdd ((congrMul (.eqRefl _) (coefficientAbove _ _ _ _ (le_refl _))).eqTrans (mul_zero _))
        (coefficientLeading _ _ _)).eqTrans (zero_add _))
  · exact (cg4 _ (PRA.proj 1 _) ((exprAdd (PRA.proj 2 _) (PRA.proj 4 _)).eqTrans (plus1 _)) (PRA.proj 6 _) (PRA.proj 0 _)).eqTrans
      (coefficientLeading _ _ _)

private theorem changeJ {i j : PTm n} (s h : PTm n) (eq : Prf PRAAx Γ (i ≐ j)) :
    Prf PRAAx Γ (rt i s h ≐ rt j s h) := congrApp _ (fun k => Fin.cases eq (fun _ => .eqRefl _) k)
private theorem everyRow (s h j : PTm n) (inRange : Prf PRAAx Γ (le j (succ h))) :
    Prf PRAAx Γ (rt j s h ≐ one) := by
  refine .orE (zero_or_succ j) ((changeJ s h Prf.hyp0).eqTrans (constantRow _ _)) ?_
  let i := pred j
  let eq := j ≐ succ i
  have je : Prf PRAAx (eq::Γ) eq := Prf.hyp0
  have bound : Prf PRAAx (eq::Γ) (le i h) := (succ_monus_succ _ _).eqSymm.eqTrans (le_congr je (.eqRefl _) inRange.wk)
  apply Prf.eqTrans (changeJ s h je)
  refine .orE (lt_or_eq_of_le bound) (interiorRow _ _ _ Prf.hyp0) ?_
  exact (changeJ s h (congrSucc Prf.hyp0)).eqTrans (leadingRow _ _)

private abbrev clip (f : PR (k+1)) : PR (k+2) := .comp clipR (fun _ => atStep f)
private abbrev allP (f : PR (k+1)) : PR (k+1) := .prec (numeral 1) (binary mulR (.proj 1) (clip f))
private abbrev pr (i s h : PTm n) := app (allP (program _ row)) (push i (env s h))
private theorem prS (i s h : PTm n) (ih : Prf PRAAx Γ (pr i s h ≐ one)) (r : Prf PRAAx Γ (rt i s h ≐ one)) :
    Prf PRAAx Γ (pr (succ i) s h ≐ one) := by
  refine (PRA.precSucc _ _ i (env s h)).eqTrans <| (PRA.comp mulR _ _).eqTrans <| (mulRead _).eqTrans ?_
  refine (congrMul ((PRA.proj 1 _).eqTrans ih) ?_).eqTrans (one_mul _)
  exact (PRA.comp clipR _ _).eqTrans ((congrApp clipR (fun _ => (stepRead _ _ _ _).eqTrans r)).eqTrans (clipS zero))

private theorem subRep {l : Nat} (σ : Env n l) (p i : PTm n) :
    Syn.subst σ (repunit p i) = repunit (Syn.subst σ p) (Syn.subst σ i) := by
  change app _ _ = app _ _; congr 1; funext j
  rcases ((by decide : ∀ j : Fin 2, j=0 ∨ j=1) j) with h|h <;> subst j <;> rfl
private theorem subPr {l : Nat} (σ : Env n l) (i s h : PTm n) :
    Syn.subst σ (pr i s h) = pr (Syn.subst σ i) (Syn.subst σ s) (Syn.subst σ h) := by
  change app _ _ = app _ _; congr 1; funext j
  rcases ((by decide : ∀ j : Fin 7, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6) j) with e|e|e|e|e|e|e <;> subst j <;>
    first | rfl | exact PTm.subst_num _ _ | exact PTm.subst_succ _ _ | 
      change Syn.subst σ (succ (succ s)) = succ (succ (Syn.subst σ s)); simp | 
      change Syn.subst σ (repunit (succ (succ s)) h) = repunit (succ (succ (Syn.subst σ s))) (Syn.subst σ h); simp only [subRep,PTm.subst_succ]
private abbrev I : Fm PTm 3 := le (Syn.var 0) (succ (succ (Syn.var 2))) ⟶
    pr (Syn.var 0) (Syn.var 1) (Syn.var 2) ≐ one
private theorem succeeds (s h i : PTm n) (bound : Prf PRAAx Γ (le i (succ (succ h)))) :
    Prf PRAAx Γ (pr i s h ≐ one) := by
  have all : Prf PRAAx [] I := by
    apply LeanProofs.IPRA.ind I (show I.QF from ⟨trivial,trivial⟩)
    · simp only [I,le,Fm.subst_imp,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,PTm.subst_num,subPr,Syn.subst_var,Syn.inst_zero,Syn.inst_one,inst_two]
      exact .impI ((PRA.precZero _ _ _).eqTrans (numRead 1 _))
    · simp only [I,le,Fm.subst_imp,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,PTm.subst_num,subPr,Syn.subst_var,Syn.repl_zero,repl_one,repl_two]
      let i : PTm 3 := Syn.var 0
      let h : PTm 3 := Syn.var 2
      let A := le (succ i) (succ (succ h))
      have small : Prf PRAAx (A::[I]) A := Prf.hyp0
      exact .impI (prS _ _ _ (.impE Prf.hyp1 (le_trans (le_succ_self _) small)) (everyRow _ _ _
        ((succ_monus_succ _ _).eqSymm.eqTrans small)))
  have out := LeanProofs.IPRA.inst (Γ := Γ) all (three i s h)
  simp only [I,le,Fm.subst_imp,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,PTm.subst_num,subPr,Syn.subst_var] at out
  exact .impE out bound

/-- The literal productEquals scan accepts the full geometric-series
quotient of X^(h+1)-1 by X-1, uniformly over all integer bases p>=2. -/
theorem geometricProduct (s h : PTm n) : Prf PRAAx Γ (app productEquals (env s h) ≐ one) := by
  have len : reads (Γ := Γ) (v "e"+v "h"+1 : E pc) (env s h) (succ (succ h)) :=
    (exprAdd ((exprAdd (PRA.proj 1 _) (PRA.proj 3 _)).eqTrans (plus1 _)) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm
  exact (ofBound (allP (program _ row)) _ (env s h) _ len).eqTrans (succeeds _ _ _ (le_refl _))

#print axioms geometricProduct
end GRHPort.RootOfUnity
