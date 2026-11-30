import Horner
namespace GRHPort.LinearTest
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)
open GRHPort.Scan GRHPort.Division GRHPort.Horner
open scoped Fm
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
variable {n k : Nat} {Γ : List (Fm PTm n)} {ctx : List String} {x : Env ctx.length n}

private abbrev one : PTm n := num 1
private abbrev rctx := "j"::pc
private abbrev coeffAt (i : E rctx) : E rctx := call monicAt [v "p",v "h",v "b",i]
private abbrev original : E rctx := sumTo "i" (v "j"+1) summand
private abbrev shortened : E rctx :=
  v "a" * coeffAt (v "j") + iteE (v "j") (coeffAt (v "j"-1)) 0
private abbrev target : E rctx := call monicAt [v "p",v "e"+v "h",v "w",v "j"]
private abbrev compareRow (z : E rctx) := eqB (modE z (v "p")) target
abbrev hornerCode := program pc (allTo "j" (v "e"+v "h"+1) (compareRow shortened))

private theorem callFour (f : PR 4) {a b c d : E ctx} {A B C D : PTm n}
    (ha : reads (Γ := Γ) a x A) (hb : reads (Γ := Γ) b x B) (hc : reads (Γ := Γ) c x C) (hd : reads (Γ := Γ) d x D) :
    reads (Γ := Γ) (call f [a,b,c,d]) x (app f (env4 A B C D)) := by
  refine (PRA.comp f _ _).eqTrans (congrApp f ?_); intro i
  rcases ((by decide : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3) i) with h|h|h|h <;> subst i <;> assumption

private abbrev eqAt (j s a h b w : PTm n) := terms original (push j (six (succ s) one a h b w)) ≐
  terms shortened (push j (six (succ s) one a h b w))

private theorem equalAtZero (s a h b w : PTm n) (small : Prf PRAAx Γ (le (succ a) (succ s))) :
    Prf PRAAx Γ (eqAt zero s a h b w) := by
  apply Prf.eqTrans (convolutionConstant _ _ _ _ _ small)
  apply Prf.eqSymm
  refine (exprAdd (exprMul (PRA.proj 3 _) (callFour _ (PRA.proj 1 _) (PRA.proj 4 _) (PRA.proj 5 _) (PRA.proj 0 _)))
    (iteZ (PRA.proj 0 _) (numRead 0 _))).eqTrans (add_zero _)

private theorem equalAtSucc (j s a h b w : PTm n) (small : Prf PRAAx Γ (le (succ a) (succ s))) :
    Prf PRAAx Γ (eqAt (succ j) s a h b w) := by
  apply Prf.eqTrans (convolutionSuccessor _ _ _ _ _ _ small)
  apply Prf.eqSymm
  refine exprAdd (exprMul (PRA.proj 3 _) (callFour _ (PRA.proj 1 _) (PRA.proj 4 _) (PRA.proj 5 _) (PRA.proj 0 _)))
    (iteS (PRA.proj 0 _) (callFour _ (PRA.proj 1 _) (PRA.proj 4 _) (PRA.proj 5 _) ?_))
  exact (exprSub (PRA.proj 0 _) (numRead 1 _)).eqTrans ((succ_monus_succ _ _).eqTrans (monus_zero _))

private theorem changeJ (f : E rctx) (e : Env 6 n) {j i : PTm n} (v : Prf PRAAx Γ (j ≐ i)) :
    Prf PRAAx Γ (terms f (push j e) ≐ terms f (push i e)) :=
  congrApp _ (fun u => Fin.cases v (fun _ => .eqRefl _) u)

private theorem equalAtIndex (j s a h b w : PTm n) (small : Prf PRAAx Γ (le (succ a) (succ s))) :
    Prf PRAAx Γ (eqAt j s a h b w) := by
  refine .orE (zero_or_succ j) ?_ ?_
  · exact (changeJ original _ Prf.hyp0).eqTrans ((equalAtZero _ _ _ _ _ small.wk).eqTrans (changeJ shortened _ Prf.hyp0).eqSymm)
  · exact (changeJ original _ Prf.hyp0).eqTrans ((equalAtSucc _ _ _ _ _ _ small.wk).eqTrans (changeJ shortened _ Prf.hyp0).eqSymm)

private theorem eqBit {a b : E ctx} {u v : PTm n} (ha : reads (Γ := Γ) a x u) (hb : reads (Γ := Γ) b x v) :
    reads (Γ := Γ) (eqB a b) x (app isZeroR (fun _ => monus u v) * app isZeroR (fun _ => monus v u)) :=
  exprMul (call1 isZeroR (exprSub ha hb)) (call1 isZeroR (exprSub hb ha))

private theorem rows (j s a h b w : PTm n) (small : Prf PRAAx Γ (le (succ a) (succ s))) :
    Prf PRAAx Γ (terms (compareRow original) (push j (six (succ s) one a h b w)) ≐
       terms (compareRow shortened) (push j (six (succ s) one a h b w))) :=
  (eqBit (remainderRead (equalAtIndex j s a h b w small) (PRA.proj 1 _ : reads (v "p" : E rctx) _ _)) (Prf.eqRefl _)).eqTrans
    (eqBit (remainderRead (Prf.eqRefl _) (PRA.proj 1 _ : reads (v "p" : E rctx) _ _)) (Prf.eqRefl _)).eqSymm

private abbrev clipped (f : PR (k+1)) : PR (k+2) := .comp clipR (fun _ => atStep f)
private abbrev allProgram (f : PR (k+1)) : PR (k+1) := .prec (numeral 1) (binary mulR (.proj 1) (clipped f))
private abbrev allPre (f : PR (k+1)) (j : PTm n) (x : Env k n) := app (allProgram f) (push j x)
private theorem allZ (f : PR (k+1)) (x : Env k n) : Prf PRAAx Γ (allPre f zero x ≐ one) :=
  (PRA.precZero _ _ _).eqTrans (numRead 1 _)
private theorem allS (f : PR (k+1)) (i : PTm n) (x : Env k n) :
    Prf PRAAx Γ (allPre f (succ i) x ≐ allPre f i x * app clipR (fun _ => app f (push i x))) := by
  refine (PRA.precSucc _ _ i x).eqTrans <| (PRA.comp mulR _ _).eqTrans <| (mulRead _).eqTrans ?_
  exact congrMul (PRA.proj 1 _) ((PRA.comp clipR _ _).eqTrans (congrApp clipR (fun _ => stepRead _ _ _ _)))

private abbrev env (u : Env 5 n) := six (succ (u 0)) one (u 1) (u 2) (u 3) (u 4)
private abbrev pre (g : E rctx) (j : PTm n) (u : Env 5 n) := allPre (program _ (compareRow g)) j (env u)
private theorem subPre {l : Nat} (g : E rctx) (σ : Env n l) (i : PTm n) (u : Env 5 n) :
    Syn.subst σ (pre g i u) = pre g (Syn.subst σ i) (fun j => Syn.subst σ (u j)) := by
  change app _ _ = app _ _; congr 1; funext j
  rcases ((by decide : ∀ j : Fin 7, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6) j) with h|h|h|h|h|h|h <;> subst j <;> first | rfl | exact PTm.subst_num _ _ | exact PTm.subst_succ _ _

private abbrev A (u : Env 5 n) := le (succ (u 1)) (succ (u 0))
private abbrev Inv : Fm PTm 6 := A liftEnv ⟶ (pre original count liftEnv ≐ pre shortened count liftEnv)
private theorem prefixEq (j : PTm n) (u : Env 5 n) (small : Prf PRAAx Γ (A u)) :
    Prf PRAAx Γ (pre original j u ≐ pre shortened j u) := by
  have all : Prf PRAAx [] Inv := by
    apply LeanProofs.IPRA.ind Inv (show Inv.QF from ⟨trivial,trivial⟩)
    · simp only [Inv,A,le,Fm.subst_imp,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,subPre,count,Syn.subst_var,Syn.inst_zero]
      exact .impI ((allZ _ _).eqTrans (allZ _ _).eqSymm)
    · simp only [Inv,A,le,Fm.subst_imp,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,subPre,count,Syn.subst_var,Syn.repl_zero]
      apply Prf.impI
      have ih : Prf PRAAx (A liftEnv::[Inv]) (pre original count liftEnv ≐ pre shortened count liftEnv) :=
        .impE Prf.hyp1 Prf.hyp0
      exact (allS _ _ _).eqTrans ((congrMul ih (congrApp clipR (fun _ => rows _ _ _ _ _ _ Prf.hyp0))).eqTrans (allS _ _ _).eqSymm)
  have out := LeanProofs.IPRA.inst (Γ := Γ) all (push j u)
  simp only [Inv,A,le,Fm.subst_imp,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,subPre,count,Syn.subst_var] at out
  exact .impE out small

/-- Exact equality of the two Boolean coefficient checks for every linear
divisor word a<p, arbitrary quotient word b and arbitrary target w. -/
theorem productHorner (s a h b w : PTm n) (small : Prf PRAAx Γ (le (succ a) (succ s))) :
    Prf PRAAx Γ (app productEquals (six (succ s) one a h b w) ≐ app hornerCode (six (succ s) one a h b w)) := by
  let e := six (succ s) one a h b w
  let u := five s a h b w
  let bound : E pc := v "e"+v "h"+1
  let L := terms bound e
  have read (z : E rctx) : Prf PRAAx Γ (terms (allTo "j" bound (compareRow z)) e ≐ pre z L u) :=
    ofBound (allProgram (program _ (compareRow z))) _ e L (.eqRefl _)
  exact (read original).eqTrans ((prefixEq L u small).eqTrans (read shortened).eqSymm)

#print axioms productHorner
end GRHPort.LinearTest
