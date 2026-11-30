import Division
namespace GRHPort.Horner
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)
open GRHPort.Scan GRHPort.Division
open scoped Fm
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
variable {n k : Nat} {Γ : List (Fm PTm n)} {ctx : List String} {x : Env ctx.length n}
private abbrev one : PTm n := num 1
abbrev C (p d w j : PTm n) := app monicAt (env4 p d w j)

private theorem strictDiff {a b : PTm n} (h : Prf PRAAx Γ (le (succ b) a)) :
    Prf PRAAx Γ (monus a b ≐ succ (monus a (succ b))) := by
  have e := (eq_add_of_le h).eqTrans ((succ_add _ _).eqTrans (add_succ _ _).eqSymm)
  exact (congrMonus e (.eqRefl _)).eqTrans (add_monus' _ _)

private theorem addOne {a b : E ctx} {u : PTm n} (ha : reads (Γ := Γ) a x u) (hb : reads (Γ := Γ) b x one) :
    reads (Γ := Γ) (a+b) x (succ u) := (exprAdd ha hb).eqTrans (succ_eq_add_one _).eqSymm

private abbrev digit (w p j : PTm n) := R (Q w (power p j)) p
theorem coefficientBelow (p d w j : PTm n) (lt : Prf PRAAx Γ (le (succ j) d)) :
    Prf PRAAx Γ (C p d w j ≐ digit w p j) := by
  apply iteZ ((exprMul (Prf.eqRefl _) (failLe (PRA.proj 1 _) (PRA.proj 3 _) (strictDiff lt))).eqTrans (mul_zero _))
  apply iteS (u := zero) (topLe (addOne (PRA.proj 3 _) (numRead 1 _)) (PRA.proj 1 _) lt)
  exact remainderRead (call2 quotientR (PRA.proj 2 _) (call2 powR (PRA.proj 0 _) (PRA.proj 3 _))) (PRA.proj 0 _)

theorem coefficientAbove (p d w j : PTm n) (lt : Prf PRAAx Γ (le (succ d) j)) :
    Prf PRAAx Γ (C p d w j ≐ zero) := by
  apply iteZ ((exprMul (failLe (PRA.proj 3 _) (PRA.proj 1 _) (strictDiff lt)) (Prf.eqRefl _)).eqTrans (zero_mul _))
  exact iteZ (failLe (addOne (PRA.proj 3 _) (numRead 1 _)) (PRA.proj 1 _)
    (strictDiff (le_trans lt (le_succ_self j)))) (numRead 0 _)

theorem coefficientLeading (p d w : PTm n) : Prf PRAAx Γ (C p d w d ≐ one) :=
  iteS (u := zero) ((exprMul (topLe (PRA.proj 3 _) (PRA.proj 1 _) (le_refl _))
    (topLe (PRA.proj 1 _) (PRA.proj 3 _) (le_refl _))).eqTrans (one_mul _)) (numRead 1 _)

private theorem pairCong (f : PR 2) {a b c d : PTm n} (h : Prf PRAAx Γ (a ≐ c)) (g : Prf PRAAx Γ (b ≐ d)) :
    Prf PRAAx Γ (app f (pair a b) ≐ app f (pair c d)) := by
  apply congrApp; intro j; rcases (show j=0 ∨ j=1 by omega) with e|e <;> subst j <;> assumption

theorem constantDigit (s a : PTm n) (small : Prf PRAAx Γ (le (succ a) (succ s))) :
    Prf PRAAx Γ (digit a (succ s) zero ≐ a) := by
  have q := divideWitness (Γ := Γ) a zero a zero
    (((add_zero _).eqSymm.eqTrans (congrAdd ((mul_comm _ _).eqTrans (one_mul _)).eqSymm (.eqRefl _)))) (le_refl _)
  have e := (pairCong quotientR (Prf.eqRefl a) (powerZ (succ s))).eqTrans q.andE₁
  exact (congrMonus e (congrMul (pairCong quotientR e (.eqRefl _)) (.eqRefl _))).eqTrans
    (divideWitness a s zero a ((zero_add a).eqSymm.eqTrans (congrAdd (zero_mul _).eqSymm (.eqRefl _))) small).andE₂

theorem coefficientConstant (s t a : PTm n) (small : Prf PRAAx Γ (le (succ a) (succ s))) :
    Prf PRAAx Γ (C (succ s) (succ t) a zero ≐ a) :=
  (coefficientBelow _ _ _ _ ((succ_monus_succ _ _).eqTrans (zero_le _))).eqTrans (constantDigit _ _ small)

private theorem callFour (f : PR 4) {a b c d : E ctx} {A B C D : PTm n}
    (ha : reads (Γ := Γ) a x A) (hb : reads (Γ := Γ) b x B) (hc : reads (Γ := Γ) c x C) (hd : reads (Γ := Γ) d x D) :
    reads (Γ := Γ) (call f [a,b,c,d]) x (app f (env4 A B C D)) := by
  refine (PRA.comp f _ _).eqTrans (congrApp f ?_); intro i
  rcases ((by decide : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3) i) with h|h|h|h <;> subst i <;> assumption

abbrev pc := ["p","e","a","h","b","w"]
abbrev summand : E ("i"::"j"::pc) :=
  call monicAt [v "p",v "e",v "a",v "i"] * call monicAt [v "p",v "h",v "b",v "j"-v "i"]
abbrev evalEnv (u : Env 6 n) := push (u 0) (six (u 1) one (u 2) (u 3) (u 4) (u 5))
abbrev prefixConv (i : PTm n) (u : Env 6 n) := sumPrefix (program _ summand) i (evalEnv u)
private theorem tailRow (i : PTm n) (u : Env 6 n) :
    Prf PRAAx Γ (terms summand (push (succ (succ i)) (evalEnv u)) ≐ zero) := by
  let params := push (succ (succ i)) (evalEnv u)
  have first : reads (Γ := Γ) (call monicAt [v "p",v "e",v "a",v "i"] : E ("i"::"j"::pc)) params zero :=
    (callFour _ (PRA.proj 2 _) (PRA.proj 3 _) (PRA.proj 4 _) (PRA.proj 0 _)).eqTrans
      (coefficientAbove _ _ _ _ ((succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _))))
  exact (exprMul (b := call monicAt [v "p",v "h",v "b",v "j"-v "i"]) first (Prf.eqRefl _)).eqTrans (zero_mul _)

private theorem subPre {l : Nat} (σ : Env n l) (i : PTm n) (u : Env 6 n) :
    Syn.subst σ (prefixConv i u) = prefixConv (Syn.subst σ i) (fun j => Syn.subst σ (u j)) := by
  change app _ _ = app _ _; congr 1; funext j
  rcases ((by decide : ∀ j : Fin 8, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7) j) with h|h|h|h|h|h|h|h <;> subst j <;> first | rfl | exact PTm.subst_num _ _

private abbrev Tail : Fm PTm 7 := prefixConv (succ (succ count)) liftEnv ≐ prefixConv (num 2) liftEnv
private theorem twoTerms (i : PTm n) (u : Env 6 n) :
    Prf PRAAx Γ (prefixConv (succ (succ i)) u ≐ prefixConv (num 2) u) := by
  have all : Prf PRAAx [] Tail := by
    apply LeanProofs.IPRA.ind Tail trivial
    · simp only [Tail,Fm.subst_eq,subPre,PTm.subst_succ,PTm.subst_num,count,Syn.subst_var,Syn.inst_zero]
      exact .eqRefl _
    · simp only [Tail,Fm.subst_eq,subPre,PTm.subst_succ,PTm.subst_num,count,Syn.subst_var,Syn.repl_zero]
      have stay (e : Env 6 7) (j : PTm 7) : Prf PRAAx [Tail] (prefixConv (succ (succ (succ j))) e ≐ prefixConv (succ (succ j)) e) :=
        (sumNext _ _ _).eqTrans ((congrAdd (.eqRefl _) (tailRow j e)).eqTrans (add_zero _))
      exact (stay _ _).eqTrans Prf.hyp0
  have out := LeanProofs.IPRA.inst (Γ := Γ) all (push i u)
  simp only [Tail, Fm.subst_eq, subPre, PTm.subst_succ, PTm.subst_num, count, Syn.subst_var] at out
  exact out

abbrev convolution (j p a h b w : PTm n) := terms (sumTo "i" (v "j"+1) summand) (push j (six p one a h b w))

private theorem rowZero (j s a h b w : PTm n) (small : Prf PRAAx Γ (le (succ a) (succ s))) :
    Prf PRAAx Γ (terms summand (push zero (push j (six (succ s) one a h b w))) ≐ a*C (succ s) h b j) :=
  exprMul ((callFour _ (PRA.proj 2 _) (PRA.proj 3 _) (PRA.proj 4 _) (PRA.proj 0 _)).eqTrans (coefficientConstant _ _ _ small))
    (callFour _ (PRA.proj 2 _) (PRA.proj 5 _) (PRA.proj 6 _) ((exprSub (PRA.proj 1 _) (PRA.proj 0 _)).eqTrans (monus_zero _)))

private theorem rowOne (j p a h b w : PTm n) :
    Prf PRAAx Γ (terms summand (push one (push (succ j) (six p one a h b w))) ≐ C p h b j) := by
  apply Prf.eqTrans _ (one_mul _)
  apply exprMul
  · exact (callFour _ (PRA.proj 2 _) (PRA.proj 3 _) (PRA.proj 4 _) (PRA.proj 0 _)).eqTrans (coefficientLeading _ _ _)
  · exact callFour _ (PRA.proj 2 _) (PRA.proj 5 _) (PRA.proj 6 _) ((exprSub (PRA.proj 1 _) (PRA.proj 0 _)).eqTrans
      ((succ_monus_succ _ _).eqTrans (monus_zero _)))

/-- Constant coefficient of the original convolution by X+a. -/
theorem convolutionConstant (s a h b w : PTm n) (small : Prf PRAAx Γ (le (succ a) (succ s))) :
    Prf PRAAx Γ (convolution zero (succ s) a h b w ≐ a*C (succ s) h b zero) := by
  exact (sumRead _ _ _ _ _ (addOne (PRA.proj 0 _) (numRead 1 _))).eqTrans
    ((sumNext _ _ _).eqTrans ((congrAdd (sumZero _ _) (rowZero _ _ _ _ _ _ small)).eqTrans (zero_add _)))

/-- Every positive coefficient of the original convolution by X+a,
uniform in the index, quotient degree, word, and target polynomial. -/
theorem convolutionSuccessor (j s a h b w : PTm n) (small : Prf PRAAx Γ (le (succ a) (succ s))) :
    Prf PRAAx Γ (convolution (succ j) (succ s) a h b w ≐ a*C (succ s) h b (succ j) + C (succ s) h b j) := by
  let u := six (succ j) (succ s) a h b w
  have first : Prf PRAAx Γ (prefixConv one u ≐ a*C (succ s) h b (succ j)) :=
    (sumNext _ _ _).eqTrans ((congrAdd (sumZero _ _) (rowZero _ _ _ _ _ _ small)).eqTrans (zero_add _))
  exact (sumRead _ _ _ _ _ (addOne (PRA.proj 0 _) (numRead 1 _))).eqTrans
    ((twoTerms j u).eqTrans ((sumNext _ _ _).eqTrans (congrAdd first (rowOne _ _ _ _ _ _))))

#print axioms coefficientBelow
#print axioms coefficientAbove
#print axioms coefficientLeading
#print axioms coefficientConstant
#print axioms convolutionConstant
#print axioms convolutionSuccessor
end GRHPort.Horner
