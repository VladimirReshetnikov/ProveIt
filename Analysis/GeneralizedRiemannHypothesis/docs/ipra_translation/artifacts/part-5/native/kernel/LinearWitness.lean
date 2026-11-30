import VariableWord
namespace GRHPort.LinearWitness
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)
open GRHPort.Scan GRHPort.Division GRHPort.Horner GRHPort.RadixWitness
open GRHPort.VariableWord GRHPort.FactorWitness
open scoped Fm
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
variable {n k : Nat} {Γ : List (Fm PTm n)} {ctx : List String} {x : Env ctx.length n}
private abbrev one : PTm n := num 1
private abbrev p (s : PTm n) := succ (succ s)
private abbrev env (s a h : PTm n) := six (p s) one a h (W (p s) a h) (succ s)
private abbrev row := eqB (modE (sumTo "i" (v "j"+1) summand) (v "p"))
    (call monicAt [v "p",v "e"+v "h",v "w",v "j"] : E ("j"::pc))
private abbrev rt (j s a h : PTm n) := terms row (push j (env s a h))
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

abbrev rootTest (s a h : PTm n) : Fm PTm n := R (a*D (p s) a h) (p s) ≐ succ s
private theorem dCong {i j : PTm n} (p a : PTm n) (e : Prf PRAAx Γ (i ≐ j)) :
    Prf PRAAx Γ (D p a i ≐ D p a j) := congrApp _ (fun t => Fin.cases e (fun _ => .eqRefl _) t)
private theorem constantRow (s a h : PTm n) (small : Prf PRAAx Γ (le (succ a) (p s))) (ok : Prf PRAAx Γ (rootTest s a h)) :
    Prf PRAAx Γ (rt zero s a h ≐ one) := by
  apply equal (u := succ s)
  · apply Prf.eqTrans _ ok
    apply remainderRead _ (PRA.proj 1 _)
    exact (convolutionConstant _ _ _ _ _ small).eqTrans
      (congrMul (.eqRefl _) ((decode _ _ _ _ (zero_le _)).eqTrans (dCong _ _ (monus_zero _))))
  · exact (cg4 _ (PRA.proj 1 _) ((exprAdd (PRA.proj 2 _) (PRA.proj 4 _)).eqTrans (plus1 _)) (PRA.proj 6 _) (PRA.proj 0 _)).eqTrans
      (coefficientConstant _ _ _ (le_refl _))

private theorem interiorRow (s a h j : PTm n) (small : Prf PRAAx Γ (le (succ a) (p s))) (inside : Prf PRAAx Γ (le (succ j) h)) :
    Prf PRAAx Γ (rt (succ j) s a h ≐ one) := by
  let t := monus h (succ j)
  have eq := (eq_add_of_le inside).eqTrans ((add_comm _ _).eqTrans ((add_succ _ _).eqTrans (succ_add _ _).eqSymm))
  have md := (congrMonus eq (Prf.eqRefl j)).eqTrans (add_monus _ _)
  apply equal (u := zero)
  · apply Prf.eqTrans _ (complementCancels (a*D (p s) a t) (succ s))
    apply remainderRead _ (PRA.proj 1 _)
    refine (convolutionSuccessor _ _ _ _ _ _ small).eqTrans ?_
    exact congrAdd (congrMul (.eqRefl _) (decode _ _ _ _ inside))
      ((decode _ _ _ _ (le_trans (le_succ_self _) inside)).eqTrans ((dCong _ _ md).eqTrans (dNext _ _ _)))
  · exact (cg4 _ (PRA.proj 1 _) ((exprAdd (PRA.proj 2 _) (PRA.proj 4 _)).eqTrans (plus1 _)) (PRA.proj 6 _) (PRA.proj 0 _)).eqTrans
      (cycloInterior _ _ _ (sle inside))

private theorem leadingRow (s a h : PTm n) (small : Prf PRAAx Γ (le (succ a) (p s))) :
    Prf PRAAx Γ (rt (succ h) s a h ≐ one) := by
  apply equal (u := one)
  · apply Prf.eqTrans _ (remBelow (sle (sle (zero_le s))))
    apply remainderRead _ (PRA.proj 1 _)
    exact (convolutionSuccessor _ _ _ _ _ _ small).eqTrans
      ((congrAdd ((congrMul (.eqRefl _) (coefficientAbove _ _ _ _ (le_refl _))).eqTrans (mul_zero _))
        (coefficientLeading _ _ _)).eqTrans (zero_add _))
  · exact (cg4 _ (PRA.proj 1 _) ((exprAdd (PRA.proj 2 _) (PRA.proj 4 _)).eqTrans (plus1 _)) (PRA.proj 6 _) (PRA.proj 0 _)).eqTrans
      (coefficientLeading _ _ _)

private theorem changeJ {i j : PTm n} (s a h : PTm n) (eq : Prf PRAAx Γ (i ≐ j)) :
    Prf PRAAx Γ (rt i s a h ≐ rt j s a h) := congrApp _ (fun k => Fin.cases eq (fun _ => .eqRefl _) k)
private theorem everyRow (s a h j : PTm n) (small : Prf PRAAx Γ (le (succ a) (p s))) (ok : Prf PRAAx Γ (rootTest s a h))
    (inRange : Prf PRAAx Γ (le j (succ h))) : Prf PRAAx Γ (rt j s a h ≐ one) := by
  refine .orE (zero_or_succ j) ((changeJ s a h Prf.hyp0).eqTrans (constantRow _ _ _ small.wk ok.wk)) ?_
  let i := pred j
  let eq := j ≐ succ i
  have je : Prf PRAAx (eq::Γ) eq := Prf.hyp0
  have bound : Prf PRAAx (eq::Γ) (le i h) := (succ_monus_succ _ _).eqSymm.eqTrans (le_congr je (.eqRefl _) inRange.wk)
  apply Prf.eqTrans (changeJ s a h je)
  refine .orE (lt_or_eq_of_le bound) (interiorRow _ _ _ _ small.wk.wk Prf.hyp0) ?_
  exact (changeJ s a h (congrSucc Prf.hyp0)).eqTrans (leadingRow _ _ _ small.wk.wk)
private abbrev clip (f : PR (k+1)) : PR (k+2) := .comp clipR (fun _ => atStep f)
private abbrev allP (f : PR (k+1)) : PR (k+1) := .prec (numeral 1) (binary mulR (.proj 1) (clip f))
private abbrev pr (i s a h : PTm n) := app (allP (program _ row)) (push i (env s a h))
private theorem prS (i s a h : PTm n) (ih : Prf PRAAx Γ (pr i s a h ≐ one)) (r : Prf PRAAx Γ (rt i s a h ≐ one)) :
    Prf PRAAx Γ (pr (succ i) s a h ≐ one) := by
  refine (PRA.precSucc _ _ i (env s a h)).eqTrans <| (PRA.comp mulR _ _).eqTrans <| (mulRead _).eqTrans ?_
  refine (congrMul ((PRA.proj 1 _).eqTrans ih) ?_).eqTrans (one_mul _)
  exact (PRA.comp clipR _ _).eqTrans ((congrApp clipR (fun _ => (stepRead _ _ _ _).eqTrans r)).eqTrans (clipS zero))

private theorem subW {l : Nat} (σ : Env n l) (p a i : PTm n) : Syn.subst σ (W p a i) = W (Syn.subst σ p) (Syn.subst σ a) (Syn.subst σ i) := by
  change app _ _ = app _ _; congr 1; funext j
  rcases ((by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j) with e|e|e <;> subst j <;> rfl
private theorem subD {l : Nat} (σ : Env n l) (p a i : PTm n) : Syn.subst σ (D p a i) = D (Syn.subst σ p) (Syn.subst σ a) (Syn.subst σ i) := by
  change app _ _ = app _ _; congr 1; funext j
  rcases ((by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j) with e|e|e <;> subst j <;> rfl
private theorem subQ {l : Nat} (σ : Env n l) (a b : PTm n) : Syn.subst σ (Q a b) = Q (Syn.subst σ a) (Syn.subst σ b) := by
  change app _ _ = app _ _; congr 1; funext j
  rcases ((by decide : ∀ j : Fin 2, j=0 ∨ j=1) j) with e|e <;> subst j <;> rfl
private theorem subOK {l : Nat} (σ : Env n l) (s a h : PTm n) : (rootTest s a h).subst σ = rootTest (Syn.subst σ s) (Syn.subst σ a) (Syn.subst σ h) := by
  simp only [rootTest,p,GRHPort.Division.R,Fm.subst_eq,PTm.subst_monus,PTm.subst_mul,PTm.subst_succ,subQ,subD]
private theorem subPr {l : Nat} (σ : Env n l) (i s a h : PTm n) :
    Syn.subst σ (pr i s a h) = pr (Syn.subst σ i) (Syn.subst σ s) (Syn.subst σ a) (Syn.subst σ h) := by
  change app _ _ = app _ _; congr 1; funext j
  rcases ((by decide : ∀ j : Fin 7, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6) j) with e|e|e|e|e|e|e <;> subst j <;>
    first | rfl | exact PTm.subst_num _ _ | exact PTm.subst_succ _ _ |
      change Syn.subst σ (succ (succ s)) = succ (succ (Syn.subst σ s)); simp |
      change Syn.subst σ (W (succ (succ s)) a h) = W (succ (succ (Syn.subst σ s))) (Syn.subst σ a) (Syn.subst σ h); simp only [subW,PTm.subst_succ]
private abbrev premises (i s a h : PTm n) : Fm PTm n := (le (succ a) (p s) ⋏ rootTest s a h) ⋏ le i (succ (succ h))
private abbrev I : Fm PTm 4 := premises (Syn.var 0) (Syn.var 1) (Syn.var 2) (Syn.var 3) ⟶
    pr (Syn.var 0) (Syn.var 1) (Syn.var 2) (Syn.var 3) ≐ one
private theorem succeeds (i s a h : PTm n) (prem : Prf PRAAx Γ (premises i s a h)) : Prf PRAAx Γ (pr i s a h ≐ one) := by
  have all : Prf PRAAx [] I := by
    apply LeanProofs.IPRA.ind I (show I.QF from ⟨⟨⟨trivial,trivial⟩,trivial⟩,trivial⟩)
    · simp only [I,premises,p,le,Fm.subst_imp,Fm.subst_and,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,PTm.subst_num,rootTest,GRHPort.Division.R,PTm.subst_mul,subD,subQ,subPr,Syn.subst_var,Syn.inst_zero,Syn.inst_one,inst_two,inst_three]
      exact .impI ((PRA.precZero _ _ _).eqTrans (numRead 1 _))
    · simp only [I,premises,p,le,Fm.subst_imp,Fm.subst_and,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,PTm.subst_num,rootTest,GRHPort.Division.R,PTm.subst_mul,subD,subQ,subPr,Syn.subst_var,Syn.repl_zero,repl_one,repl_two,repl_three]
      let i : PTm 4 := Syn.var 0
      let s : PTm 4 := Syn.var 1
      let a : PTm 4 := Syn.var 2
      let h : PTm 4 := Syn.var 3
      let A := premises (succ i) s a h
      have hyp : Prf PRAAx (A::[I]) A := Prf.hyp0
      exact .impI (prS _ _ _ _ (.impE Prf.hyp1 (.andI hyp.andE₁ (le_trans (le_succ_self _) hyp.andE₂)))
        (everyRow _ _ _ _ hyp.andE₁.andE₁ hyp.andE₁.andE₂ ((succ_monus_succ _ _).eqSymm.eqTrans hyp.andE₂)))
  have out := LeanProofs.IPRA.inst (Γ := Γ) all (env4 i s a h)
  simp only [I,premises,p,le,Fm.subst_imp,Fm.subst_and,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,PTm.subst_num,rootTest,GRHPort.Division.R,PTm.subst_mul,subD,subQ,subPr,Syn.subst_var] at out
  exact .impE out prem

theorem candidateProduct (s a h : PTm n) (small : Prf PRAAx Γ (le (succ a) (p s))) (ok : Prf PRAAx Γ (rootTest s a h)) :
    Prf PRAAx Γ (app productEquals (env s a h) ≐ one) := by
  have len : reads (Γ := Γ) (v "e"+v "h"+1 : E pc) (env s a h) (succ (succ h)) :=
    (exprAdd ((exprAdd (PRA.proj 1 _) (PRA.proj 3 _)).eqTrans (plus1 _)) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm
  exact (ofBound (allP (program _ row)) _ (env s a h) _ len).eqTrans (succeeds _ _ _ _ (.andI (.andI small ok) (le_refl _)))
private theorem callSix (f : PR 6) {a b c d e g : E ctx} {A B C D E G : PTm n}
    (ha : reads (Γ := Γ) a x A) (hb : reads (Γ := Γ) b x B) (hc : reads (Γ := Γ) c x C) (hd : reads (Γ := Γ) d x D)
    (he : reads (Γ := Γ) e x E) (hg : reads (Γ := Γ) g x G) :
    reads (Γ := Γ) (call f [a,b,c,d,e,g]) x (app f (six A B C D E G)) := by
  refine (PRA.comp f _ _).eqTrans (congrApp f ?_); intro i
  rcases ((by decide : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5) i) with h|h|h|h|h|h <;> subst i <;> assumption

private abbrev ctxD := ["p","e","a","d","w"]
private abbrev compare : E ("b"::ctxD) := call productEquals [v "p",v "e",v "a",v "d"-v "e",v "b",v "w"]

private abbrev anyP (f : PR (k+1)) : PR (k+1) := .prec zeroR (.comp clipR (fun _ => binary addR (.proj 1) (atStep f)))
private abbrev ed (s a h : PTm n) := five (p s) one a (succ h) (succ s)

/-- A single constant-row comparison suffices to construct a successful witness for the original divisibility scan at any candidate a<p. -/
theorem divisorOfRoot (s a h : PTm n) (small : Prf PRAAx Γ (le (succ a) (p s))) (ok : Prf PRAAx Γ (rootTest s a h)) : Prf PRAAx Γ (app divides (ed s a h) ≐ one) := by
  let env := ed s a h
  let w := W (p s) a h
  have which : reads (Γ := Γ) (v "d"-v "e" : E ctxD) env h :=
    (exprSub (PRA.proj 3 _) (PRA.proj 1 _)).eqTrans ((succ_monus_succ _ _).eqTrans (monus_zero _))
  have hit : Prf PRAAx Γ (app (program _ compare) (push w env) ≐ one) :=
    (callSix _ (PRA.proj 1 _) (PRA.proj 2 _) (PRA.proj 3 _)
      ((exprSub (PRA.proj 4 _) (PRA.proj 2 _)).eqTrans ((succ_monus_succ _ _).eqTrans (monus_zero _)))
      (PRA.proj 0 _) (PRA.proj 5 _)).eqTrans (candidateProduct s a h small ok)
  have existsRow := someWitness (program _ compare) w (power (p s) h) env (wordFits s a h) hit
  have range : reads (Γ := Γ) (powE (PacketLanguage.v "p") (PacketLanguage.v "d"-PacketLanguage.v "e") : E ctxD) env (power (p s) h) :=
    call2 powR (PRA.proj 0 _) which
  have a := (ofBound (anyP (program _ compare)) _ env _ range).eqTrans existsRow
  exact (exprMul (topLe (PRA.proj 1 _) (PRA.proj 3 _) ((succ_monus_succ _ _).eqTrans (zero_le _))) a).eqTrans (one_mul _)


#print axioms candidateProduct
#print axioms divisorOfRoot
end GRHPort.LinearWitness
