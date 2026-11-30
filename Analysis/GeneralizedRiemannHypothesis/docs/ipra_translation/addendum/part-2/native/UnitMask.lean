import FactorScan
namespace GRHPort.Scan
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus)
open scoped Fm
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
variable {n k : Nat} {Γ : List (Fm PTm n)} {ctx : List String} {x : Env ctx.length n}

theorem exprAdd {a b : E ctx} {u v : PTm n} (ha : reads (Γ := Γ) a x u) (hb : reads (Γ := Γ) b x v) :
    reads (Γ := Γ) (a+b) x (u+v) :=
  (PRA.comp addR _ _).eqTrans ((addRead _).eqTrans (congrAdd ha hb))
theorem exprMul {a b : E ctx} {u v : PTm n} (ha : reads (Γ := Γ) a x u) (hb : reads (Γ := Γ) b x v) :
    reads (Γ := Γ) (a*b) x (u*v) :=
  (PRA.comp mulR _ _).eqTrans ((mulRead _).eqTrans (congrMul ha hb))
theorem exprSub {a b : E ctx} {u v : PTm n} (ha : reads (Γ := Γ) a x u) (hb : reads (Γ := Γ) b x v) :
    reads (Γ := Γ) (a-b) x (monus u v) :=
  (PRA.comp subR _ _).eqTrans ((subRead _).eqTrans (congrMonus ha hb))
theorem call1 (f : PR 1) {a : E ctx} {u : PTm n} (ha : reads (Γ := Γ) a x u) :
    reads (Γ := Γ) (call f [a]) x (app f (fun _ => u)) := by
  refine (PRA.comp f _ _).eqTrans (congrApp f ?_)
  intro i; have h : i=0 := by omega
  subst i; exact ha
theorem call2 (f : PR 2) {a b : E ctx} {u v : PTm n}
    (ha : reads (Γ := Γ) a x u) (hb : reads (Γ := Γ) b x v) :
    reads (Γ := Γ) (call f [a,b]) x (app f (pair u v)) := by
  refine (PRA.comp f _ _).eqTrans (congrApp f ?_)
  intro i; have hi : i=0 ∨ i=1 := by omega
  rcases hi with h|h <;> subst i <;> assumption

private theorem unaryEnv (a : PTm n) : (fun _ : Fin 1 => a) = push a emp := by
  funext i; have h : i=0 := by omega
  subst i; rfl

theorem isZ : Prf PRAAx Γ (app isZeroR (fun _ => (zero : PTm n)) ≐ num 1)  := by
  rw [unaryEnv]; exact (PRA.precZero _ _ Fin.elim0).eqTrans (numRead 1 _)
theorem isS (a : PTm n) : Prf PRAAx Γ (app isZeroR (fun _ => succ a) ≐ zero)  := by
  rw [unaryEnv]; exact (PRA.precSucc _ _ a Fin.elim0).eqTrans (zeroK_eq _)
theorem clipS (a : PTm n) : Prf PRAAx Γ (app clipR (fun _ => succ a) ≐ num 1)  := by
  rw [unaryEnv]; exact (PRA.precSucc _ _ a Fin.elim0).eqTrans (numRead 1 _)
theorem iteS {a b c : E ctx} {u v : PTm n}
    (ha : reads (Γ := Γ) a x (succ u)) (hb : reads (Γ := Γ) b x v) :
    reads (Γ := Γ) (iteE a b c) x v := by
  have pos := (call1 clipR ha).eqTrans (clipS u)
  have neg := (call1 isZeroR ha).eqTrans (isS u)
  have yes := (exprMul pos hb).eqTrans (one_mul _)
  have no := (exprMul neg (Prf.eqRefl (terms c x))).eqTrans (zero_mul _)
  exact (exprAdd yes no).eqTrans (add_zero _)

theorem topLe {a b : E ctx} {u v : PTm n} (ha : reads (Γ := Γ) a x u)
    (hb : reads (Γ := Γ) b x v) (e : Prf PRAAx Γ (monus u v ≐ zero)) :
    reads (Γ := Γ) (leB a b) x (num 1) :=
  (call1 isZeroR ((exprSub ha hb).eqTrans e)).eqTrans isZ

theorem failLe {a b : E ctx} {u v t : PTm n} (ha : reads (Γ := Γ) a x u)
    (hb : reads (Γ := Γ) b x v) (e : Prf PRAAx Γ (monus u v ≐ succ t)) :
    reads (Γ := Γ) (leB a b) x zero :=
  (call1 isZeroR ((exprSub ha hb).eqTrans e)).eqTrans (isS _)

theorem equalZeros {a b : E ctx} (ha : reads (Γ := Γ) a x zero) (hb : reads (Γ := Γ) b x zero) :
    reads (Γ := Γ) (eqB a b) x (num 1) :=
  (exprMul (topLe ha hb (monus_self _)) (topLe hb ha (monus_self _))).eqTrans (one_mul _)
theorem unequalSZ {a b : E ctx} {u : PTm n}
    (ha : reads (Γ := Γ) a x (succ u)) (hb : reads (Γ := Γ) b x zero) :
    reads (Γ := Γ) (eqB a b) x zero :=
  (exprMul (failLe ha hb (monus_zero _)) (Prf.eqRefl (terms (leB b a) x))).eqTrans (zero_mul _)

abbrev mxPrefix (f : PR (k+1)) (i : PTm n) (x : Env k n) :=
  app (.prec zeroR (binary maxR (.proj 1) (atStep f))) (push i x)
theorem mxZ (f : PR (k+1)) (x : Env k n) : Prf PRAAx Γ (mxPrefix f zero x ≐ zero) :=
  (PRA.precZero _ _ _).eqTrans (zeroK_eq _)
theorem mxNext (f : PR (k+1)) (i : PTm n) (x : Env k n) :
    Prf PRAAx Γ (mxPrefix f (succ i) x ≐ app maxR (pair (mxPrefix f i x) (app f (push i x)))) := by
  refine (PRA.precSucc _ _ i x).eqTrans <| (PRA.comp maxR _ _).eqTrans (congrApp maxR ?_)
  intro j; have h : j=0 ∨ j=1 := by omega
  rcases h with e|e <;> subst j
  · exact PRA.proj 1 _
  · exact stepRead _ _ _ _

theorem mxAtZero (y : PTm n) :
    Prf PRAAx Γ (app maxR (pair zero y) ≐ y) := by
  refine (PRA.comp addR _ _).eqTrans <| (addRead _).eqTrans ?_
  apply Prf.eqTrans _ (zero_add y)
  apply congrAdd (PRA.proj 0 _)
  refine (PRA.comp subR _ _).eqTrans <| (subRead _).eqTrans ?_
  exact (congrMonus (PRA.proj 1 _) (PRA.proj 0 _)).eqTrans (monus_zero _)

abbrev body : E ["i","a","b"] := v "i" * leB (v "i"*v "b") (v "a")
abbrev coeff := program _ body

private theorem zeroBody (b : PTm n) :
    reads (Γ := Γ) body (push zero (pair (num 1) b)) zero :=
  (exprMul (PRA.proj 0 _) (.eqRefl _)).eqTrans (zero_mul _)

theorem maxPush {f : PR (k+1)} {i w : PTm n} {e : Env k n}
    (h : Prf PRAAx Γ (mxPrefix f i e ≐ zero))
    (t : Prf PRAAx Γ (app f (push i e) ≐ w)) :
    Prf PRAAx Γ (mxPrefix f (succ i) e ≐ w) := by
  refine (mxNext _ _ _).eqTrans <| Prf.eqTrans (congrApp maxR (us := pair zero w) ?_) (mxAtZero _)
  intro j; have hj : j=0 ∨ j=1 := by omega
  rcases hj with a|a <;> subst j <;> assumption

private theorem quotOne {b u w : PTm n} (eb : b = succ u)
    (h : reads (Γ := Γ) body (push (num 1) (pair (num 1) b)) w) :
    Prf PRAAx Γ (app quotientR (pair (num 1) b) ≐ w) := by
  subst b
  apply iteS (PRA.proj 1 _)
  have bound : reads (ctx := ["a","b"]) (Γ := Γ) (v (ctx := ["a","b"]) "a"+1) (pair (num 1) (succ u)) (num 2) :=
    (exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans ((succ_add _ _).eqTrans (congrSucc (zero_add _)))
  apply Prf.eqTrans (ofBound _ _ _ _ bound)
  exact maxPush (f := coeff) (i := num 1) (maxPush (i := zero) (mxZ _ _) (zeroBody _)) h

theorem quotOneAtOne :
    Prf PRAAx Γ (app quotientR (pair (num 1 : PTm n) (num 1)) ≐ num 1) := by
  apply quotOne (u := zero) rfl
  have ok : reads (ctx := ["i","a","b"]) (Γ := Γ) (leB (v "i"*v "b") (v "a")) (push (num 1) (pair (num 1 : PTm n) (num 1))) (num 1) := topLe ((exprMul (PRA.proj 0 _) (PRA.proj 2 _)).eqTrans
    (one_mul _)) (PRA.proj 1 _) (monus_self (num 1 : PTm n))
  exact (exprMul (PRA.proj 0 _) ok).eqTrans (one_mul _)

theorem quotOneAtTwoPlus (u : PTm n) :
    Prf PRAAx Γ (app quotientR (pair (num 1) (succ (succ u))) ≐ zero) := by
  apply quotOne rfl
  have fail : reads (ctx := ["i","a","b"]) (Γ := Γ) (leB (v "i"*v "b") (v "a")) (push (num 1) (pair (num 1) (succ (succ u)))) zero := failLe ((exprMul (PRA.proj 0 _) (PRA.proj 2 _)).eqTrans
    (one_mul _)) (PRA.proj 1 _) ((succ_monus_succ (succ u) zero).eqTrans (monus_zero _))
  exact (exprMul (PRA.proj 0 _) fail).eqTrans (mul_zero _)

theorem modOneOne {a b : E ctx} (ha : reads (Γ := Γ) a x (num 1)) (hb : reads (Γ := Γ) b x (num 1)) :
    reads (Γ := Γ) (modE a b) x zero :=
  (exprSub ha ((exprMul ((call2 quotientR ha hb).eqTrans quotOneAtOne) hb).eqTrans (one_mul _))).eqTrans (monus_self _)
theorem modOneTwoPlus {a b : E ctx} {u : PTm n}
    (ha : reads (Γ := Γ) a x (num 1)) (hb : reads (Γ := Γ) b x (succ (succ u))) :
    reads (Γ := Γ) (modE a b) x (num 1) :=
  (exprSub ha ((exprMul ((call2 quotientR ha hb).eqTrans (quotOneAtTwoPlus _)) hb).eqTrans (zero_mul _))).eqTrans (monus_zero _)
end GRHPort.Scan
