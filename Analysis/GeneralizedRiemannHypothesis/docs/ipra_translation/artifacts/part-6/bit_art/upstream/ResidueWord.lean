import QuotientEdge
namespace GRHPort.Scan
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)
open scoped Fm
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
variable {n k : Nat} {Γ : List (Fm PTm n)} {ctx : List String} {x : Env ctx.length n}

private abbrev powG : PR 3 := binary mulR (.proj 1) (.proj 2)
private abbrev powA : PR 2 := .prec (numeral 1) powG
abbrev power (b e : PTm n) := app powR (pair b e)
private theorem powFront (b e : PTm n) :
    Prf PRAAx Γ (power b e ≐ app powA (pair e b)) := by
  refine (PRA.comp powA _ _).eqTrans (congrApp powA ?_)
  intro i; rcases (show i=0 ∨ i=1 by omega) with h|h <;> subst i <;> exact PRA.proj _ _
theorem powerZ (b : PTm n) : Prf PRAAx Γ (power b zero ≐ num 1) :=
  (powFront _ _).eqTrans <| (PRA.precZero _ _ (fun _ => b)).eqTrans (numRead 1 _)
private theorem powerS (b j : PTm n) : Prf PRAAx Γ (power b (succ j) ≐ power b j * b) :=
  (powFront _ _).eqTrans <| (PRA.precSucc _ _ j (fun _ => b)).eqTrans <|
    (PRA.comp mulR _ _).eqTrans <| (mulRead _).eqTrans <|
      congrMul ((PRA.proj 1 _).eqTrans (powFront _ _).eqSymm) (PRA.proj 2 _)
private theorem pos2step {a : PTm n} (j : PTm n) (h : Prf PRAAx Γ (power (num 2) j ≐ succ a)) :
    Prf PRAAx Γ (power (num 2) (succ j) ≐ succ (succ (a * num 2))) :=
  (powerS _ _).eqTrans <| (congrMul h (.eqRefl _)).eqTrans <| (succ_mul _ _).eqTrans <|
    (add_succ _ _).eqTrans <| congrSucc ((add_succ _ _).eqTrans (congrSucc (add_zero _)))
private theorem shape {t a : PTm n} (h : Prf PRAAx Γ (t ≐ succ a)) :
    Prf PRAAx Γ (t ≐ succ (pred t)) :=
  h.eqTrans <| congrSucc ((congrPred h).eqTrans (pred_succ _)).eqSymm
private theorem subPower {k : Nat} (σ : Env n k) (b j : PTm n) :
    Syn.subst σ (power b j) = power (Syn.subst σ b) (Syn.subst σ j) := by
  change app _ _ = app _ _; congr 1; funext i
  rcases ((by decide : ∀ j : Fin 2, j=0 ∨ j=1) i) with h|h <;> subst i <;> rfl
private abbrev P : Fm PTm 1 :=
  power (num 2) (Syn.var 0) ≐ succ (pred (power (num 2) (Syn.var 0)))
private theorem pos2 (j : PTm n) :
    Prf PRAAx Γ (power (num 2) j ≐ succ (pred (power (num 2) j))) := by
  have h : Prf PRAAx [] P := by
    apply LeanProofs.IPRA.ind P trivial
    · simp only [P, Fm.subst_eq, PTm.subst_succ, PTm.subst_pred, subPower, PTm.subst_num, Syn.subst_var, Syn.inst_zero]
      exact shape (powerZ _)
    · simp only [P, Fm.subst_eq, PTm.subst_succ, PTm.subst_pred, subPower, PTm.subst_num, Syn.subst_var, Syn.repl_zero]
      exact shape (pos2step _ (show Prf PRAAx [P] P from Prf.hyp0))
  have out := LeanProofs.IPRA.inst (Γ := Γ) h (fun _ => j)
  simp only [P, Fm.subst_eq, PTm.subst_succ, PTm.subst_pred, subPower, PTm.subst_num, Syn.subst_var] at out
  exact out

private theorem modZero {a b : E ctx} (ha : reads (Γ := Γ) a x zero) :
    reads (Γ := Γ) (modE a b) x zero :=
  (exprSub ha (.eqRefl _)).eqTrans (zero_monus _)
private theorem modPrev {a b : E ctx} {v : PTm n}
    (ha : reads (Γ := Γ) a x v) (hb : reads (Γ := Γ) b x (succ v)) :
    reads (Γ := Γ) (modE a b) x v :=
  (exprSub ha ((exprMul ((call2 quotientR ha hb).eqTrans (qPrev v)) hb).eqTrans (zero_mul _))).eqTrans (monus_zero _)
private theorem modSelf {a b : E ctx} {v : PTm n}
    (ha : reads (Γ := Γ) a x (succ v)) (hb : reads (Γ := Γ) b x (succ v)) :
    reads (Γ := Γ) (modE a b) x zero :=
  (exprSub ha ((exprMul ((call2 quotientR ha hb).eqTrans (qSelf v)) hb).eqTrans (one_mul _))).eqTrans (monus_self _)
private theorem digit0 {a b j : E ctx} (ha : reads (Γ := Γ) a x zero) :
    reads (Γ := Γ) (digitE a b j) x zero :=
  modZero ((call2 quotientR ha (.eqRefl _)).eqTrans (qZero _))
private theorem digit1Start {a b j : E ctx} (ha : reads (Γ := Γ) a x (num 1))
    (hb : reads (Γ := Γ) b x (num 2)) (hj : reads (Γ := Γ) j x zero) :
    reads (Γ := Γ) (digitE a b j) x (num 1) :=
  modOneTwoPlus ((call2 quotientR ha ((call2 powR hb hj).eqTrans (powerZ _))).eqTrans quotOneAtOne) hb
private theorem digit1Tail {a b j : E ctx} {i : PTm n} (ha : reads (Γ := Γ) a x (num 1))
    (hb : reads (Γ := Γ) b x (num 2)) (hj : reads (Γ := Γ) j x (succ i)) :
    reads (Γ := Γ) (digitE a b j) x zero :=
  modZero ((call2 quotientR ha ((call2 powR hb hj).eqTrans (pos2step i (pos2 i)))).eqTrans (quotOneAtTwoPlus _))

private abbrev rctx := ["i","d","H","u","v","p"]
abbrev coeffRow : E rctx :=
    (modE (digitE (v "u") (v "H"+2) (v "i") +
        v "p" - modE (digitE (v "v") (v "H"+2) (v "i")) (v "p")) (v "p")) *
      powE (v "p") (v "i")
private abbrev venv (d p : PTm n) := five d zero zero (num 1) p
private abbrev rpref (j d p : PTm n) := sumPrefix (program _ coeffRow) j (venv d p)
private abbrev rrow (j d p : PTm n) := terms coeffRow (push j (venv d p))

private theorem rFirst (d l : PTm n) :
    Prf PRAAx Γ (rrow zero d (succ (succ l)) ≐ succ l) := by
  let p := succ (succ l)
  let env := push zero (venv d p)
  have base : reads (ctx := rctx) (Γ := Γ) (v "H"+2) env (num 2) :=
    (exprAdd (PRA.proj 2 _) (numRead 2 _)).eqTrans (zero_add _)
  have pden : reads (ctx := rctx) (Γ := Γ) (v "p") env p := PRA.proj 5 _
  have word : reads (ctx := rctx) (Γ := Γ) (digitE (v "v") (v "H"+2) (v "i")) env (num 1) :=
    digit1Start (PRA.proj 4 _) base (PRA.proj 0 _)
  have inner := (modOneTwoPlus word pden)
  have left : reads (ctx := rctx) (Γ := Γ) (digitE (v "u") (v "H"+2) (v "i")+v "p") env p :=
    (exprAdd (digit0 (PRA.proj 3 _)) pden).eqTrans (zero_add _)
  have diff := (exprSub left inner).eqTrans ((succ_monus_succ (succ l) zero).eqTrans (monus_zero _))
  have coeff := modPrev diff pden
  exact (exprMul coeff ((call2 powR pden (PRA.proj 0 _)).eqTrans (powerZ p))).eqTrans ((mul_comm _ _).eqTrans (one_mul _))

private theorem rRest (i d l : PTm n) :
    Prf PRAAx Γ (rrow (succ i) d (succ (succ l)) ≐ zero) := by
  let p := succ (succ l)
  let env := push (succ i) (venv d p)
  have base : reads (ctx := rctx) (Γ := Γ) (v "H"+2) env (num 2) :=
    (exprAdd (PRA.proj 2 _) (numRead 2 _)).eqTrans (zero_add _)
  have pden : reads (ctx := rctx) (Γ := Γ) (v "p") env p := PRA.proj 5 _
  have word : reads (ctx := rctx) (Γ := Γ) (digitE (v "v") (v "H"+2) (v "i")) env zero :=
    digit1Tail (PRA.proj 4 _) base (PRA.proj 0 _)
  have left : reads (ctx := rctx) (Γ := Γ) (digitE (v "u") (v "H"+2) (v "i")+v "p") env p :=
    (exprAdd (digit0 (PRA.proj 3 _)) pden).eqTrans (zero_add _)
  have diff := (exprSub left (modZero (b := v "p") word)).eqTrans (monus_zero _)
  exact (exprMul (modSelf diff pden) (.eqRefl _)).eqTrans (zero_mul _)

private theorem subRes {k : Nat} (σ : Env n k) (j d p : PTm n) :
    Syn.subst σ (rpref j d p) = rpref (Syn.subst σ j) (Syn.subst σ d) (Syn.subst σ p) := by
  change app _ _ = app _ _; congr 1; funext i
  rcases ((by decide : ∀ j : Fin 6, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5) i) with h|h|h|h|h|h <;>
    subst i <;> first | rfl | exact PTm.subst_zero _ | exact PTm.subst_num _ _
private abbrev Rinv : Fm PTm 3 :=
  rpref (succ (Syn.var 0)) (Syn.var 1) (succ (succ (Syn.var 2))) ≐ succ (Syn.var 2)
theorem residueCyclo (i l : PTm n) :
    Prf PRAAx Γ (residue (succ i) zero zero (num 1) (succ (succ l)) ≐ succ l) := by
  have h : Prf PRAAx [] Rinv := by
    apply LeanProofs.IPRA.ind Rinv trivial
    · simp only [Rinv, Fm.subst_eq, subRes, PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.inst_one, inst_two]
      exact (sumNext _ _ _).eqTrans ((congrAdd (sumZero _ _) (rFirst _ _)).eqTrans (zero_add _))
    · simp only [Rinv, Fm.subst_eq, subRes, PTm.subst_succ, Syn.subst_var, Syn.repl_zero, repl_one, repl_two]
      exact (sumNext _ _ _).eqTrans ((congrAdd (.eqRefl _) (rRest _ _ _)).eqTrans ((add_zero _).eqTrans Prf.hyp0))
  have out := LeanProofs.IPRA.inst (Γ := Γ) h (three i (succ i) l)
  simp only [Rinv, Fm.subst_eq, subRes, PTm.subst_succ, Syn.subst_var] at out
  exact (sumRead "i" (v "d") coeffRow _ _ (PRA.proj 0 _)).eqTrans out

/-- The exact cyclotomic input, after both the literal residue and the two
bounded scans have been reduced within the object theory. -/
theorem cycloFirst (l i : PTm n) :
    let p := succ (succ l)
    let d := succ i
    Prf PRAAx Γ (app rootDegree (six d zero zero (num 1) p (num 1)) ≐ linearDivisors p d (succ l)) := by
  dsimp only
  refine (rootOne l i zero zero (num 1)).eqTrans ?_
  apply congrApp
  intro j
  rcases ((by decide : ∀ j : Fin 6, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5) j) with h|h|h|h|h|h <;>
    subst j <;> first | exact .eqRefl _ | exact residueCyclo _ _

#print axioms residueCyclo
#print axioms cycloFirst
end GRHPort.Scan
