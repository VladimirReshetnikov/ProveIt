import ResidueWord
namespace GRHPort.UnitDegree
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)
open GRHPort.Scan
open scoped Fm
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
variable {n k : Nat} {Γ : List (Fm PTm n)} {ctx : List String} {x : Env ctx.length n}
private abbrev one : PTm n := num 1
private theorem mulOne (a : PTm n) : Prf PRAAx Γ (a * one ≐ a) := (mul_comm _ _).eqTrans (one_mul _)
private theorem maxEq {a b : PTm n} (h : Prf PRAAx Γ (le a b)) :
    Prf PRAAx Γ (app maxR (pair a b) ≐ b) := by
  refine (PRA.comp addR _ _).eqTrans <| (addRead _).eqTrans <| Prf.eqTrans ?_ (eq_add_of_le h).eqSymm
  exact congrAdd (PRA.proj 0 _) ((PRA.comp subR _ _).eqTrans ((subRead _).eqTrans (congrMonus (PRA.proj 1 _) (PRA.proj 0 _))))
private theorem maxZero (a : PTm n) : Prf PRAAx Γ (app maxR (pair a zero) ≐ a) := by
  refine (PRA.comp addR _ _).eqTrans <| (addRead _).eqTrans <| Prf.eqTrans ?_ (add_zero _)
  exact congrAdd (PRA.proj 0 _) ((PRA.comp subR _ _).eqTrans ((subRead _).eqTrans ((congrMonus (PRA.proj 1 _) (PRA.proj 0 _)).eqTrans (zero_monus _))))
private theorem pairCg (f : PR 2) {a b c d : PTm n} (h : Prf PRAAx Γ (a ≐ c)) (g : Prf PRAAx Γ (b ≐ d)) :
    Prf PRAAx Γ (app f (pair a b) ≐ app f (pair c d)) := by
  apply congrApp; intro j; rcases (show j=0 ∨ j=1 by omega) with e|e <;> subst j <;> assumption
private theorem strictDiff {a b : PTm n} (h : Prf PRAAx Γ (le (succ b) a)) :
    Prf PRAAx Γ (monus a b ≐ succ (monus a (succ b))) := by
  have e := (eq_add_of_le h).eqTrans ((succ_add _ _).eqTrans (add_succ _ _).eqSymm)
  exact (congrMonus e (.eqRefl _)).eqTrans (add_monus' _ _)
private abbrev pre (j a b : PTm n) := mxPrefix coeff j (pair a b)
private theorem subPre {m : Nat} (σ : Env n m) (j a b : PTm n) :
    Syn.subst σ (pre j a b) = pre (Syn.subst σ j) (Syn.subst σ a) (Syn.subst σ b) := by
  change app _ _ = app _ _; congr 1; funext t
  rcases ((by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) t) with e|e|e <;> subst t <;> rfl
private theorem qrYes (i a b : PTm n) (h : Prf PRAAx Γ (le (i*b) a)) :
    Prf PRAAx Γ (qrow i a b ≐ i) := (exprMul (PRA.proj 0 _)
      (topLe (exprMul (PRA.proj 0 _) (PRA.proj 2 _)) (PRA.proj 1 _) h)).eqTrans (mulOne _)
private theorem qrNo (i a b z : PTm n) (h : Prf PRAAx Γ (monus (i*b) a ≐ succ z)) :
    Prf PRAAx Γ (qrow i a b ≐ zero) := (exprMul (PRA.proj 0 _)
      (failLe (exprMul (PRA.proj 0 _) (PRA.proj 2 _)) (PRA.proj 1 _) h)).eqTrans (mul_zero _)
private abbrev Inv : Fm PTm 3 := le (pre (Syn.var 0) (Syn.var 1) (Syn.var 2)) (Syn.var 0)
private theorem preBound (j a b : PTm n) : Prf PRAAx Γ (le (pre j a b) j) := by
  have h : Prf PRAAx [] Inv := by
    apply LeanProofs.IPRA.ind Inv trivial
    · simp only [Inv, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_zero, subPre, Syn.subst_var, Syn.inst_zero, Syn.inst_one, inst_two]
      exact le_congr (mxZ _ _).eqSymm (.eqRefl _) (le_refl _)
    · simp only [Inv, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_zero, subPre, Syn.subst_var, Syn.repl_zero, repl_one, repl_two]
      let j : PTm 3 := Syn.var 0
      let a : PTm 3 := Syn.var 1
      let b : PTm 3 := Syn.var 2
      have ih : Prf PRAAx [Inv] (le (pre j a b) j) := Prf.hyp0
      refine .orE (zero_or_succ (monus (j*b) a)) ?_ ?_
      · have step := (mxNext _ _ _).eqTrans ((pairCg maxR (.eqRefl _) (qrYes j a b Prf.hyp0)).eqTrans (maxEq ih.wk))
        exact le_congr step.eqSymm (.eqRefl _) (le_succ_self _)
      · have step := (mxNext (Γ := (monus (j*b) a ≐ succ (pred (monus (j*b) a)))::[Inv]) _ _ _).eqTrans ((pairCg maxR (.eqRefl _) (qrNo j a b _ Prf.hyp0)).eqTrans (maxZero _))
        exact le_congr step.eqSymm (.eqRefl _) (le_trans ih.wk (le_succ_self _))
  have out := LeanProofs.IPRA.inst (Γ := Γ) h (three j a b)
  simp only [Inv, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_zero, subPre, Syn.subst_var] at out
  exact out
private theorem openQ (a b : PTm n) : Prf PRAAx Γ (app quotientR (pair a (succ b)) ≐ pre (succ a) a (succ b)) := by
  apply iteS (PRA.proj 1 _)
  exact ofBound _ _ _ _ ((exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm)
theorem quotientOne (a : PTm n) : Prf PRAAx Γ (app quotientR (pair a one) ≐ a) := by
  have bit := qrYes (Γ := Γ) a a one (le_congr (mulOne _).eqSymm (.eqRefl _) (le_refl _))
  exact (openQ _ _).eqTrans <| (mxNext _ _ _).eqTrans <| (pairCg maxR (.eqRefl _) bit).eqTrans (maxEq (preBound _ _ _))

private abbrev Empty : Fm PTm 3 := le (succ (Syn.var 1)) (Syn.var 2) ⟶ pre (succ (Syn.var 0)) (Syn.var 1) (Syn.var 2) ≐ zero
private theorem qEmpty (j a b : PTm n) (h : Prf PRAAx Γ (le (succ a) b)) : Prf PRAAx Γ (pre (succ j) a b ≐ zero) := by
  have all : Prf PRAAx [] Empty := by
    apply LeanProofs.IPRA.ind Empty (show Empty.QF from ⟨trivial,trivial⟩)
    · simp only [Empty, le, Fm.subst_imp, Fm.subst_eq, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, subPre, Syn.subst_var, Syn.inst_zero, Syn.inst_one, inst_two]
      exact .impI (maxPush (mxZ _ _) ((exprMul (PRA.proj 0 _) (Prf.eqRefl _)).eqTrans (zero_mul _)))
    · simp only [Empty, le, Fm.subst_imp, Fm.subst_eq, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, subPre, Syn.subst_var, Syn.repl_zero, repl_one, repl_two]
      let i : PTm 3 := Syn.var 0
      let u : PTm 3 := Syn.var 1
      let v : PTm 3 := Syn.var 2
      let A := le (succ u) v
      have inc : Prf PRAAx (A::[Empty]) (le v ((succ i)*v)) :=
        le_congr (.eqRefl _) (succ_mul _ _).eqSymm (le_add_left _ _)
      apply Prf.impI
      exact maxPush (.impE (show Prf PRAAx (A::[Empty]) Empty from Prf.hyp1) Prf.hyp0)
        (qrNo _ _ _ _ (strictDiff (le_trans Prf.hyp0 inc)))
  have out := LeanProofs.IPRA.inst (Γ := Γ) all (three j a b)
  simp only [Empty, le, Fm.subst_imp, Fm.subst_eq, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, subPre, Syn.subst_var] at out
  exact .impE out h
theorem quotientBelow (a b : PTm n) (h : Prf PRAAx Γ (le (succ a) (succ b))) :
    Prf PRAAx Γ (app quotientR (pair a (succ b)) ≐ zero) := (openQ _ _).eqTrans (qEmpty _ _ _ h)
theorem modBelow {a b : E ctx} {A B : PTm n} (ha : reads (Γ := Γ) a x A)
    (hb : reads (Γ := Γ) b x (succ B)) (h : Prf PRAAx Γ (le (succ A) (succ B))) :
    reads (Γ := Γ) (modE a b) x A :=
  (exprSub ha ((exprMul ((call2 quotientR ha hb).eqTrans (quotientBelow _ _ h)) hb).eqTrans (zero_mul _))).eqTrans (monus_zero _)
theorem modByOne {a b : E ctx} {A : PTm n} (ha : reads (Γ := Γ) a x A)
    (hb : reads (Γ := Γ) b x one) : reads (Γ := Γ) (modE a b) x zero :=
  (exprSub ha ((exprMul ((call2 quotientR ha hb).eqTrans (quotientOne _)) hb).eqTrans (mulOne _))).eqTrans (monus_self _)
private theorem sle {a b : PTm n} (h : Prf PRAAx Γ (le a b)) : Prf PRAAx Γ (le (succ a) (succ b)) :=
  (succ_monus_succ _ _).eqTrans h
private abbrev bit (b : Bool) : PTm n := if b then one else zero
private abbrev rel (b : Bool) (a w : PTm n) : Fm PTm n := if b then a ≐ w else le (succ a) w
private theorem equalAt {a b : E ctx} {t : PTm n} (ha : reads (Γ := Γ) a x t) (hb : reads (Γ := Γ) b x t) :
    reads (Γ := Γ) (eqB a b) x one :=
  (exprMul (topLe ha hb (monus_self _)) (topLe hb ha (monus_self _))).eqTrans (one_mul _)
private theorem cmp {a b : E ctx} {u w : PTm n} (f : Bool) (h : Prf PRAAx Γ (rel f u w))
    (ha : reads (Γ := Γ) a x u) (hb : reads (Γ := Γ) b x w) : reads (Γ := Γ) (eqB a b) x (bit f) := by
  cases f with
  | false => exact (exprMul (Prf.eqRefl _) (failLe hb ha (strictDiff h))).eqTrans (mul_zero _)
  | true => exact equalAt (ha.eqTrans h) hb
private theorem sub0 {a b : E ctx} {u : PTm n} (ha : reads (Γ := Γ) a x u) (hb : reads (Γ := Γ) b x zero) :
    reads (Γ := Γ) (a-b) x u := (exprSub ha hb).eqTrans (monus_zero _)
private theorem add1 {a b : E ctx} {u : PTm n} (ha : reads (Γ := Γ) a x u) (hb : reads (Γ := Γ) b x one) :
    reads (Γ := Γ) (a+b) x (succ u) := (exprAdd ha hb).eqTrans (succ_eq_add_one _).eqSymm
private theorem plus0 {a b : E ctx} {u : PTm n} (ha : reads (Γ := Γ) a x u) (hb : reads (Γ := Γ) b x zero) :
    reads (Γ := Γ) (a+b) x u := (exprAdd ha hb).eqTrans (add_zero _)
private theorem atConst (b a : PTm n) (lt : Prf PRAAx Γ (le (succ a) (succ b))) :
    Prf PRAAx Γ (app monicAt (env4 (succ b) one a zero) ≐ a) := by
  apply iteZ
  · exact cmp false (le_refl _) (PRA.proj 3 _) (PRA.proj 1 _)
  apply iteS (u := zero)
  · exact topLe (add1 (PRA.proj 3 _) (numRead 1 _)) (PRA.proj 1 _) (le_refl _)
  exact modBelow ((call2 quotientR (PRA.proj 2 _) ((call2 powR (PRA.proj 0 _) (PRA.proj 3 _)).eqTrans
    (powerZ _))).eqTrans (quotientOne _)) (PRA.proj 0 _) lt
private theorem atLead (p d a : PTm n) : Prf PRAAx Γ (app monicAt (env4 p d a d) ≐ one) :=
  iteS (u := zero) (equalAt (PRA.proj 3 _) (PRA.proj 1 _)) (numRead 1 _)
private theorem atZeroOne (p : PTm n) : Prf PRAAx Γ (app monicAt (env4 p zero zero one) ≐ zero) := by
  apply iteZ (unequalSZ (PRA.proj 3 _) (PRA.proj 1 _))
  exact iteZ (failLe (add1 (PRA.proj 3 _) (numRead 1 _)) (PRA.proj 1 _) (monus_zero _)) (numRead 0 _)
private theorem callFour (f : PR 4) {a b c d : E ctx} {A B C D : PTm n}
    (ha : reads (Γ := Γ) a x A) (hb : reads (Γ := Γ) b x B) (hc : reads (Γ := Γ) c x C) (hd : reads (Γ := Γ) d x D) :
    reads (Γ := Γ) (call f [a,b,c,d]) x (app f (env4 A B C D)) := by
  refine (PRA.comp f _ _).eqTrans (congrApp f ?_); intro i
  rcases ((by decide : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3) i) with h|h|h|h <;> subst i <;> assumption
private abbrev pc := ["p","e","a","h","b","w"]
private abbrev cr : E ("i"::"j"::pc) := call monicAt [v "p",v "e",v "a",v "i"] *
    call monicAt [v "p",v "h",v "b",v "j"-v "i"]
private abbrev row : E ("j"::pc) := eqB (modE (sumTo "i" (v "j"+1) cr) (v "p"))
    (call monicAt [v "p",v "e"+v "h",v "w",v "j"])
private abbrev env (p a w : PTm n) := six p one a zero zero w
private theorem convolution (p a w : PTm n) (hg : Prf PRAAx Γ (le (succ a) (succ p))) :
    Prf PRAAx Γ (terms (sumTo "i" (v "j"+1) cr) (push zero (env (succ p) a w)) ≐ a) := by
  let u := push zero (env (succ p) a w)
  have r : reads (Γ := Γ) cr (push zero u) a := by
    apply Prf.eqTrans _ (mulOne _); apply exprMul
    · exact (callFour _ (PRA.proj 2 _) (PRA.proj 3 _) (PRA.proj 4 _) (PRA.proj 0 _)).eqTrans (atConst p a hg)
    · exact (callFour _ (PRA.proj 2 _) (PRA.proj 5 _) (PRA.proj 6 _) (sub0 (PRA.proj 1 _) (PRA.proj 0 _))).eqTrans (atLead _ _ _)
  exact (sumRead _ _ _ _ _ (add1 (PRA.proj 0 _) (numRead 1 _))).eqTrans <|
    (sumNext _ _ _).eqTrans ((congrAdd (sumZero _ _) r).eqTrans (zero_add _))
private theorem convolutionHigh (p a w : PTm n) :
    Prf PRAAx Γ (terms (sumTo "i" (v "j"+1) cr) (push one (env p a w)) ≐ one) := by
  let u := push one (env p a w)
  have r₀ : reads (Γ := Γ) cr (push zero u) zero := by
    exact (exprMul (Prf.eqRefl _) ((callFour _ (PRA.proj 2 _) (PRA.proj 5 _) (PRA.proj 6 _) (sub0 (PRA.proj 1 _) (PRA.proj 0 _))).eqTrans (atZeroOne _))).eqTrans (mul_zero _)
  have r₁ : reads (Γ := Γ) cr (push one u) one := by
    apply Prf.eqTrans _ (one_mul _); apply exprMul
    · exact (callFour _ (PRA.proj 2 _) (PRA.proj 3 _) (PRA.proj 4 _) (PRA.proj 0 _)).eqTrans (atLead _ _ _)
    · exact (callFour _ (PRA.proj 2 _) (PRA.proj 5 _) (PRA.proj 6 _) ((exprSub (PRA.proj 1 _) (PRA.proj 0 _)).eqTrans (monus_self _))).eqTrans (atLead _ _ _)
  have zeroPref := (sumNext _ _ _).eqTrans ((congrAdd (sumZero _ _) r₀).eqTrans (zero_add _))
  exact (sumRead _ _ _ _ _ (add1 (PRA.proj 0 _) (numRead 1 _))).eqTrans <|
    (sumNext _ _ _).eqTrans ((congrAdd zeroPref r₁).eqTrans (zero_add _))
private theorem clipBit (b : Bool) : Prf PRAAx Γ (app clipR (fun _ => (bit b : PTm n)) ≐ bit b) := by
  cases b with
  | true => exact clipS zero
  | false =>
    have E : (fun _ : Fin 1 => (zero : PTm n)) = push zero emp := by
      funext i; have h : i=0 := by omega
      subst i; rfl
    change Prf PRAAx Γ (app clipR (fun _ => zero) ≐ zero)
    rw [E]; exact PRA.precZero .zero _ Fin.elim0
private abbrev clipped (f : PR (k+1)) : PR (k+2) := .comp clipR (fun _ => atStep f)
private abbrev alls (f : PR (k+1)) (j : PTm n) (x : Env k n) :=
  app (.prec (numeral 1) (binary mulR (.proj 1) (clipped f))) (push j x)
private theorem allZ (f : PR (k+1)) (x : Env k n) : Prf PRAAx Γ (alls f zero x ≐ one) :=
  (PRA.precZero _ _ _).eqTrans (numRead 1 _)
private theorem allS (f : PR (k+1)) (i : PTm n) (x : Env k n) (b : Bool)
    (h : Prf PRAAx Γ (app f (push i x) ≐ bit b)) :
    Prf PRAAx Γ (alls f (succ i) x ≐ alls f i x * bit b) := by
  refine (PRA.precSucc _ _ i x).eqTrans <| (PRA.comp mulR _ _).eqTrans <| (mulRead _).eqTrans ?_
  apply congrMul (PRA.proj 1 _)
  exact (PRA.comp clipR _ _).eqTrans ((congrApp clipR (fun _ => (stepRead _ _ _ _).eqTrans h)).eqTrans (clipBit b))
private theorem prodUnit (s a w : PTm n) (f : Bool)
    (ha : Prf PRAAx Γ (le (succ a) (succ (succ s)))) (hw : Prf PRAAx Γ (le (succ w) (succ (succ s))))
    (how : Prf PRAAx Γ (rel f a w)) :
    Prf PRAAx Γ (app productEquals (env (succ (succ s)) a w) ≐ bit f) := by
  let p := succ (succ s)
  let u := env p a w
  have lo : reads (Γ := Γ) row (push zero u) (bit f) := by
    apply cmp f how
    · exact modBelow (convolution _ _ _ ha) (PRA.proj 1 _) ha
    · exact (callFour _ (PRA.proj 1 _) (plus0 (PRA.proj 2 _) (PRA.proj 4 _)) (PRA.proj 6 _) (PRA.proj 0 _)).eqTrans (atConst _ _ hw)
  have hi : reads (Γ := Γ) row (push one u) one := by
    apply equalAt
    · exact modOneTwoPlus (convolutionHigh _ _ _) (PRA.proj 1 _)
    · exact (callFour _ (PRA.proj 1 _) (plus0 (PRA.proj 2 _) (PRA.proj 4 _)) (PRA.proj 6 _) (PRA.proj 0 _)).eqTrans (atLead _ _ _)
  have oneRow := (allS (program _ row) zero u f lo).eqTrans ((congrMul (allZ _ _) (.eqRefl _)).eqTrans (one_mul _))
  refine (ofBound _ _ _ (num 2) (add1 (plus0 (PRA.proj 1 _) (PRA.proj 3 _)) (numRead 1 _))).eqTrans ?_
  exact (allS (program _ row) one u true hi).eqTrans ((congrMul oneRow (.eqRefl _)).eqTrans (mulOne _))
private abbrev anyF (f : PR (k+1)) : PR (k+1) :=
  .prec zeroR (.comp clipR (fun _ => binary addR (.proj 1) (atStep f)))
private theorem anyOne {c : List String} {name : String} {g : E c} {r : E (name::c)} (x : Env c.length n) (b : Bool)
    (h : reads (Γ := Γ) g x one) (hr : reads (Γ := Γ) r (push zero x) (bit b)) :
    reads (Γ := Γ) (anyTo name g r) x (bit b) := by
  refine (ofBound (anyF (program _ r)) _ _ _ h).eqTrans <| (PRA.precSucc _ _ zero x).eqTrans <| (PRA.comp clipR _ _).eqTrans <| Prf.eqTrans (congrApp clipR ?_) (clipBit b)
  intro i; refine (PRA.comp addR _ _).eqTrans <| (addRead _).eqTrans <| Prf.eqTrans ?_ (zero_add _)
  exact congrAdd ((PRA.proj 1 _).eqTrans <| (PRA.precZero _ _ _).eqTrans (zeroK_eq _)) ((stepRead _ _ _ _).eqTrans hr)
private theorem divUnit (s a w : PTm n) (f : Bool)
    (ha : Prf PRAAx Γ (le (succ a) (succ (succ s)))) (hw : Prf PRAAx Γ (le (succ w) (succ (succ s))))
    (how : Prf PRAAx Γ (rel f a w)) :
    Prf PRAAx Γ (app divides (five (succ (succ s)) one a one w) ≐ bit f) := by
  let p := succ (succ s)
  let x := five p one a one w
  have d : reads (ctx := ["p","e","a","d","w"]) (Γ := Γ) (v "d"-v "e") x zero :=
    (exprSub (PRA.proj 3 _) (PRA.proj 1 _)).eqTrans (monus_self _)
  have d' : reads (ctx := ["b","p","e","a","d","w"]) (Γ := Γ) (v "d"-v "e") (push zero x) zero :=
    (exprSub (PRA.proj 4 _) (PRA.proj 2 _)).eqTrans (monus_self _)
  apply Prf.eqTrans _ (one_mul _); apply exprMul (topLe (PRA.proj 1 _) (PRA.proj 3 _) (monus_self _))
  apply anyOne _ f ((call2 powR (PRA.proj 0 _) d).eqTrans (powerZ _))
  refine (PRA.comp productEquals _ _).eqTrans <| Prf.eqTrans (congrApp productEquals (us := env p a w) ?_) (prodUnit _ _ _ f ha hw how)
  intro i; rcases ((by decide : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5) i) with e|e|e|e|e|e <;>
    subst i <;> first | exact d' | exact PRA.proj _ _

private abbrev pars (s k : PTm n) := push (zero : PTm n) (env4 (succ (succ s)) k one (succ s))
private abbrev pref (i s k : PTm n) := sumPrefix (program _ fullBody) i (pars s k)
private theorem rowBit (a s k : PTm n) (f : Bool) (h : Prf PRAAx Γ (rel f a (succ s))) :
    Prf PRAAx Γ (terms fullBody (push a (pars s k)) ≐ bit f) := by
  let p := succ (succ s)
  let w := succ s
  let x := push a (pars s k)
  have ha : Prf PRAAx Γ (le (succ a) p) := by
    cases f with
    | false => exact le_trans h (le_succ_self _)
    | true => exact le_congr (congrSucc (show Prf PRAAx Γ (a ≐ w) from h)).eqSymm (.eqRefl _) (le_refl _)
  have t : reads (ctx := ["a","t","p","k","d","w"]) (Γ := Γ) (v "t"+1) x one :=
    add1 (PRA.proj 1 _) (numRead 1 _)
  apply Prf.eqTrans _ (one_mul _); apply exprMul
  · refine (PRA.comp irred _ _).eqTrans <| Prf.eqTrans (congrApp irred (us := three p one a) ?_) (irredOne _ _)
    intro j; rcases ((by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j) with e|e|e <;> subst j <;> first | exact t | exact PRA.proj _ _
  · refine (PRA.comp divides _ _).eqTrans <| Prf.eqTrans (congrApp divides (us := five p one a one w) ?_) (divUnit _ _ _ f ha (le_refl _) h)
    intro j; rcases ((by decide : ∀ j : Fin 5, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4) j) with e|e|e|e|e <;> subst j <;> first | exact t | exact PRA.proj _ _

private theorem subPref {m : Nat} (σ : Env n m) (i s k : PTm n) :
    Syn.subst σ (pref i s k) = pref (Syn.subst σ i) (Syn.subst σ s) (Syn.subst σ k) := by
  change app _ _ = app _ _; congr 1; funext j
  rcases ((by decide : ∀ j : Fin 6, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5) j) with e|e|e|e|e|e <;> subst j <;>
    first | rfl | exact PTm.subst_zero _ | exact PTm.subst_num _ _ | simp only [push, pars, env4, one, Fin.cases_zero, Fin.cases_succ, PTm.subst_succ]
private abbrev PF : Fm PTm 3 := le (Syn.var 0) (succ (Syn.var 1)) ⟶ pref (Syn.var 0) (Syn.var 1) (Syn.var 2) ≐ zero
private theorem zeroPrefix (i s k : PTm n) (h : Prf PRAAx Γ (le i (succ s))) :
    Prf PRAAx Γ (pref i s k ≐ zero) := by
  have H : Prf PRAAx [] PF := by
    apply LeanProofs.IPRA.ind PF (show PF.QF from ⟨trivial,trivial⟩)
    · simp only [PF, le, Fm.subst_imp, Fm.subst_eq, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, subPref, Syn.subst_var, Syn.inst_zero, Syn.inst_one, inst_two]
      exact .impI (sumZero _ _)
    · simp only [PF, le, Fm.subst_imp, Fm.subst_eq, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, subPref, Syn.subst_var, Syn.repl_zero, repl_one, repl_two]
      let j : PTm 3 := Syn.var 0
      let w : PTm 3 := succ (Syn.var 1)
      let A := le (succ j) w
      apply Prf.impI
      have z : Prf PRAAx (A::[PF]) (pref j (Syn.var 1) (Syn.var 2) ≐ zero) :=
        .impE (show Prf PRAAx (A::[PF]) PF from Prf.hyp1) (le_trans (le_succ_self _) Prf.hyp0)
      exact (sumNext _ _ _).eqTrans ((congrAdd z (rowBit _ _ _ false Prf.hyp0)).eqTrans (zero_add _))
  have out := LeanProofs.IPRA.inst (Γ := Γ) H (three i s k)
  simp only [PF, le, Fm.subst_imp, Fm.subst_eq, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, subPref, Syn.subst_var] at out
  exact .impE out h
private theorem powOne (p : PTm n) : Prf PRAAx Γ (power p one ≐ p) := by
  let g : PR 3 := binary mulR (.proj 1) (.proj 2)
  let f : PR 2 := .prec (numeral 1) g
  refine (PRA.comp f _ _).eqTrans <| Prf.eqTrans (congrApp f (us := pair one p) ?_) ?_
  · intro i; rcases (show i=0 ∨ i=1 by omega) with e|e <;> subst i <;> exact PRA.proj _ _
  · exact (PRA.precSucc _ _ zero (fun _ => p)).eqTrans <| (PRA.comp mulR _ _).eqTrans <|
      (mulRead _).eqTrans <| (congrMul ((PRA.proj 1 _).eqTrans <| (PRA.precZero _ _ _).eqTrans (numRead 1 _)) (PRA.proj 2 _)).eqTrans (one_mul _)
theorem factorUnit (s k : PTm n) :
    Prf PRAAx Γ (app factorSum (env4 (succ (succ s)) k one (succ s)) ≐ one) := by
  let p := succ (succ s)
  let w := succ s
  let x := pars s k
  have fin : Prf PRAAx Γ (pref p s k ≐ one) :=
    (sumNext _ _ _).eqTrans ((congrAdd (zeroPrefix w s k (le_refl _)) (rowBit w s k true (.eqRefl _))).eqTrans (zero_add _))
  have mask : reads (ctx := ["t","p","k","d","w"]) (Γ := Γ) (eqB (modE (v "k") (v "t"+1)) 0) x one :=
    equalZeros (modByOne (PRA.proj 2 _) (add1 (PRA.proj 0 _) (numRead 1 _))) (numRead 0 _)
  have cnt : reads (ctx := ["t","p","k","d","w"]) (Γ := Γ) headCount x one :=
    (sumRead _ _ _ _ p ((call2 powR (PRA.proj 1 _) (add1 (PRA.proj 0 _) (numRead 1 _))).eqTrans (powOne _))).eqTrans fin
  have rowE : reads (Γ := Γ) layer x one :=
    (exprMul ((exprMul mask (add1 (PRA.proj 0 _) (numRead 1 _))).eqTrans (one_mul _)) cnt).eqTrans (one_mul _)
  exact (factorRead _).eqTrans <| (sumNext _ _ _).eqTrans <| (congrAdd (sumZero _ _) rowE).eqTrans (zero_add _)

/-- All positive prime-power layers for the Riemann zeta specialization.
The proof works for every p≥2, with no primality assumption. -/
theorem zetaRootDegree (s j : PTm n) :
    Prf PRAAx Γ (app rootDegree (six one zero zero one (succ (succ s)) (succ j)) ≐ one) := by
  let p := succ (succ s)
  let x := six one zero zero one p (succ j)
  apply iteS (u := zero)
  · exact topLe (numRead 2 _) (PRA.proj 4 _) (sle (sle (zero_le _)))
  apply iteZ (unequalSZ (PRA.proj 5 _) (numRead 0 _))
  have word : reads (ctx := ["d","H","u","v","p","k"]) (Γ := Γ)
      (call residueWord [v "d",v "H",v "u",v "v",v "p"]) x (succ s) := by
    refine (PRA.comp residueWord _ _).eqTrans <| Prf.eqTrans (congrApp residueWord (us := five one zero zero one p) ?_) (residueCyclo zero s)
    intro i; rcases ((by decide : ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) i) with e|e|e|e|e <;> subst i <;> exact PRA.proj _ _
  refine (PRA.comp factorSum _ _).eqTrans <| Prf.eqTrans (congrApp factorSum (us := env4 p (succ j) one (succ s)) ?_) (factorUnit _ _)
  intro i; rcases ((by decide : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3) i) with e|e|e|e <;> subst i <;> first | exact word | exact PRA.proj _ _

/-- The totalized k=0 case also returns one. -/
theorem zetaRootDegreeAll (s k : PTm n) :
    Prf PRAAx Γ (app rootDegree (six one zero zero one (succ (succ s)) k) ≐ one) := by
  let p := succ (succ s)
  refine .orE (zero_or_succ k) ?_ ?_
  · apply iteS (u := zero)
    · exact topLe (numRead 2 _) (PRA.proj 4 _) (sle (sle (zero_le _)))
    exact iteS (u := zero) (equalZeros ((PRA.proj 5 _).eqTrans Prf.hyp0) (numRead 0 _)) (PRA.proj 0 _)
  · refine Prf.eqTrans (congrApp rootDegree (us := six one zero zero one p (succ (pred k))) ?_) (zetaRootDegree _ _)
    intro i; rcases ((by decide : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5) i) with e|e|e|e|e|e <;> subst i <;> first | exact .eqRefl _ | exact Prf.hyp0

#print axioms quotientOne
#print axioms quotientBelow
#print axioms factorUnit
#print axioms zetaRootDegree
#print axioms zetaRootDegreeAll
end GRHPort.UnitDegree
