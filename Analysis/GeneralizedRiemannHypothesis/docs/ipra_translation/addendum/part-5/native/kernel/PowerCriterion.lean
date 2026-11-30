import FactorEquivalence
namespace GRHPort.PowerCriterion
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)
open GRHPort.Scan GRHPort.Division GRHPort.VariableWord GRHPort.LinearWitness GRHPort.Backward GRHPort.FactorEquivalence
open scoped Fm
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
variable {n : Nat} {Γ : List (Fm PTm n)}
private abbrev one : PTm n := num 1
abbrev minusResidue (p a : PTm n) := R (monus p a) p
private theorem mulOne (a : PTm n) : Prf PRAAx Γ (a*one ≐ a) := (mul_comm _ _).eqTrans (one_mul _)
private theorem sle {a b : PTm n} (h : Prf PRAAx Γ (le a b)) : Prf PRAAx Γ (le (succ a) (succ b)) := (succ_monus_succ _ _).eqTrans h
private theorem remZero (c s : PTm n) : Prf PRAAx Γ (R (c*succ s) (succ s) ≐ zero) :=
  (divideWitness _ s c zero (add_zero _).eqSymm (sle (zero_le _))).andE₂
private theorem rmMultiple (z c s : PTm n) : Prf PRAAx Γ (R (c*succ s+z) (succ s) ≐ R z (succ s)) := by
  let p := succ s
  have e := euclidean (Γ := Γ) z s
  have eg := (congrAdd (Prf.eqRefl (c*p)) e.andE₁).eqTrans
    ((add_assoc _ _ _).eqSymm.eqTrans (congrAdd (add_mul _ _ _).eqSymm (.eqRefl _)))
  exact (divideWitness _ s (c+Q z p) (R z p) eg e.andE₂).andE₂

private theorem addLeft (a b s : PTm n) : Prf PRAAx Γ (R (a+b) (succ s) ≐ R (R a (succ s)+b) (succ s)) := by
  have e := euclidean (Γ := Γ) a s
  exact (cgR ((congrAdd e.andE₁ (.eqRefl _)).eqTrans (add_assoc _ _ _)) (Prf.eqRefl (succ s))).eqTrans (rmMultiple _ _ _)
private theorem addRight (a b s : PTm n) : Prf PRAAx Γ (R (a+b) (succ s) ≐ R (a+R b (succ s)) (succ s)) :=
  (cgR (add_comm _ _) (Prf.eqRefl _)).eqTrans ((addLeft b a s).eqTrans (cgR (add_comm _ _) (.eqRefl _)))
private theorem mulLeft (a b s : PTm n) : Prf PRAAx Γ (R (a*b) (succ s) ≐ R (R a (succ s)*b) (succ s)) := by
  let p := succ s
  have e := euclidean (Γ := Γ) a s
  have eq := (congrMul e.andE₁ (Prf.eqRefl b)).eqTrans ((add_mul _ _ _).eqTrans
    (congrAdd ((mul_assoc _ _ _).eqTrans ((congrMul (.eqRefl _) (mul_comm p b)).eqTrans (mul_assoc _ _ _).eqSymm)) (.eqRefl _)))
  exact (cgR eq (Prf.eqRefl _)).eqTrans (rmMultiple _ _ _)

private theorem dStep (s a t : PTm n) (sm : Prf PRAAx Γ (le a (base s))) :
    Prf PRAAx Γ (D (base s) a (succ t) ≐ R (D (base s) a t * minusResidue (base s) a) (base s)) := by
  let p := base s
  let v := D p a t
  let b := monus p a
  have ep := eq_add_of_le sm
  have exact0 : Prf PRAAx Γ (R (a*v + b*v) p ≐ zero) :=
    (cgR ((add_mul _ _ _).eqSymm.eqTrans ((congrMul ep.eqSymm (.eqRefl _)).eqTrans (mul_comm _ _))) (.eqRefl _)).eqTrans (remZero _ _)
  have normal : Prf PRAAx Γ (R (b*v) p ≐ R (v*minusResidue p a) p) :=
    (mulLeft _ _ _).eqTrans (cgR (mul_comm _ _) (.eqRefl _))
  have to0 := (addRight (Γ := Γ) (a*v) (b*v) (succ s)).eqTrans (cgR (congrAdd (.eqRefl _) normal) (.eqRefl _))
  exact (dNext _ _ _).eqTrans (uniqueComplement _ _ _ (euclidean _ _).andE₂ (to0.eqSymm.eqTrans exact0)).eqSymm

private theorem powerS (b i : PTm n) : Prf PRAAx Γ (power b (succ i) ≐ power b i * b) := by
  let g : PR 3 := binary mulR (.proj 1) (.proj 2)
  let f : PR 2 := .prec (numeral 1) g
  have front (u : PTm n) : Prf PRAAx Γ (power b u ≐ app f (pair u b)) := by
    refine (PRA.comp f _ _).eqTrans (congrApp f ?_)
    intro j; rcases (show j=0 ∨ j=1 by omega) with e|e <;> subst j <;> exact PRA.proj _ _
  exact (front _).eqTrans <| (PRA.precSucc _ _ i (fun _ => b)).eqTrans <|
    (PRA.comp mulR _ _).eqTrans <| (mulRead _).eqTrans <|
      congrMul ((PRA.proj 1 _).eqTrans (front _).eqSymm) (PRA.proj 2 _)
private theorem sub2 {m : Nat} (σ : Env n m) (f : PR 2) (a b : PTm n) :
    Syn.subst σ (app f (pair a b)) = app f (pair (Syn.subst σ a) (Syn.subst σ b)) := by
  change app _ _ = app _ _; congr 1; funext i
  rcases ((by decide : ∀ i : Fin 2, i=0 ∨ i=1) i) with h|h <;> subst i <;> rfl
private theorem subQ {m : Nat} (σ : Env n m) (a b : PTm n) :
    Syn.subst σ (Q a b) = Q (Syn.subst σ a) (Syn.subst σ b) := sub2 σ _ _ _
private theorem subP {m : Nat} (σ : Env n m) (a b : PTm n) :
    Syn.subst σ (power a b) = power (Syn.subst σ a) (Syn.subst σ b) := sub2 σ _ _ _
private theorem subD {m : Nat} (σ : Env n m) (p a t : PTm n) :
    Syn.subst σ (D p a t) = D (Syn.subst σ p) (Syn.subst σ a) (Syn.subst σ t) := by
  change app _ _ = app _ _; congr 1; funext i
  rcases ((by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i) with h|h|h <;> subst i <;> rfl

abbrev residuePower (s a t : PTm n) := R (power (minusResidue (base s) a) t) (base s)
private abbrev inv (s a t : PTm n) := le a (base s) ⟶ (D (base s) a t ≐ residuePower s a t)
private abbrev I : Fm PTm 3 := inv (Syn.var 1) (Syn.var 2) (Syn.var 0)

/-- The repeated modular complements equal the original powR followed
by the original remainder, on all object terms. -/
theorem dPower (s a t : PTm n) (sm : Prf PRAAx Γ (le a (base s))) : Prf PRAAx Γ (D (base s) a t ≐ residuePower s a t) := by
  have full : Prf PRAAx [] I := by
    apply LeanProofs.IPRA.ind I (show I.QF from ⟨trivial,trivial⟩)
    · simp only [I,inv,residuePower,minusResidue,base,le,GRHPort.Division.R,Fm.subst_imp,Fm.subst_eq,PTm.subst_monus,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,subQ,subP,subD,Syn.subst_var,Syn.inst_zero,Syn.inst_one,inst_two]
      apply Prf.impI
      apply Prf.eqTrans (dZero _ _)
      apply Prf.eqSymm
      refine (cgR (powerZ _) (Prf.eqRefl _)).eqTrans ?_
      exact (witness _ _ zero one ((zero_add _).eqSymm.eqTrans (congrAdd (zero_mul _).eqSymm (.eqRefl _))) (sle (sle (zero_le _)))).andE₂
    · simp only [I,inv,residuePower,minusResidue,base,le,GRHPort.Division.R,Fm.subst_imp,Fm.subst_eq,PTm.subst_monus,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,subQ,subP,subD,Syn.subst_var,Syn.repl_zero,repl_one,repl_two]
      let s : PTm 3 := Syn.var 1
      let a : PTm 3 := Syn.var 2
      let t : PTm 3 := Syn.var 0
      let p := base s
      let r := minusResidue p a
      let A := le a p
      have ih : Prf PRAAx (A::[I]) (D p a t ≐ residuePower s a t) := .impE Prf.hyp1 Prf.hyp0
      exact .impI ((dStep _ _ _ Prf.hyp0).eqTrans ((cgR (congrMul ih (.eqRefl _)) (.eqRefl _)).eqTrans
        ((mulLeft (power r t) r (succ s)).eqSymm.eqTrans (cgR (powerS _ _).eqSymm (.eqRefl _)))))
  have out := LeanProofs.IPRA.inst (Γ := Γ) full (three t s a)
  simp only [I,inv,residuePower,minusResidue,base,le,GRHPort.Division.R,Fm.subst_imp,Fm.subst_eq,PTm.subst_monus,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,subQ,subP,subD,Syn.subst_var] at out
  exact .impE out sm

private theorem sumPrevZero (s : PTm n) : Prf PRAAx Γ (R (one + succ s) (base s) ≐ zero) := by
  have eq : Prf PRAAx Γ (one+succ s ≐ base s) := (succ_add _ _).eqTrans (congrSucc (zero_add _))
  exact (cgR (eq.eqTrans (one_mul _).eqSymm) (.eqRefl _)).eqTrans (remZero _ _)

private theorem negOfPrev (s z : PTm n) (eq : Prf PRAAx Γ (R z (base s) ≐ succ s)) : Prf PRAAx Γ (complement z (base s) ≐ one) := by
  have e : Prf PRAAx Γ (R (z+one) (base s) ≐ zero) :=
    (addLeft _ _ _).eqTrans ((cgR ((congrAdd eq (.eqRefl _)).eqTrans (add_comm _ _)) (.eqRefl _)).eqTrans (sumPrevZero _))
  exact (uniqueComplement z one (succ s) (sle (sle (zero_le _))) e).eqSymm
private theorem prevOfNeg (s z : PTm n) (eq : Prf PRAAx Γ (complement z (base s) ≐ one)) : Prf PRAAx Γ (R z (base s) ≐ succ s) := by
  let p := base s
  have e := (cgR (congrAdd (Prf.eqRefl z) eq) (Prf.eqRefl p)).eqSymm.eqTrans (complementCancels z (succ s))
  have clean : Prf PRAAx Γ (R (one + R z p) p ≐ zero) :=
    (cgR (add_comm _ _) (.eqRefl _)).eqTrans ((addLeft z one (succ s)).eqSymm.eqTrans e)
  exact (uniqueComplement one (R z p) (succ s) (euclidean _ _).andE₂ clean).eqTrans
    (uniqueComplement one (succ s) (succ s) (le_refl _) (sumPrevZero _)).eqSymm

/-- Predicate equality in the object logic, now using the literal power
r^(h+1) mod p = 1, with r=(-a) mod p. -/
theorem divisorPowerEquivalence (s a h : PTm n) (sm : Prf PRAAx Γ (le (succ a) (base s))) :
    Prf PRAAx Γ (((app divides (args s a h) ≐ one) ⟶ (residuePower s a (succ h) ≐ one)) ⋏
      ((residuePower s a (succ h) ≐ one) ⟶ (app divides (args s a h) ≐ one))) := by
  let p := base s
  let z := a*D p a h
  have powerEq := dPower (Γ := Γ) s a (succ h) (le_trans (le_succ_self _) sm)
  have dEq := dNext (Γ := Γ) p a h
  apply Prf.andI
  · exact .impI (powerEq.wk.eqSymm.eqTrans (dEq.wk.eqTrans (negOfPrev s z (rootOfDivisor _ _ _ sm.wk Prf.hyp0))))
  · exact .impI (divisorOfRoot _ _ _ sm.wk (prevOfNeg s z (dEq.wk.eqSymm.eqTrans (powerEq.wk.eqTrans Prf.hyp0))))

#print axioms dPower
#print axioms divisorPowerEquivalence
end GRHPort.PowerCriterion
