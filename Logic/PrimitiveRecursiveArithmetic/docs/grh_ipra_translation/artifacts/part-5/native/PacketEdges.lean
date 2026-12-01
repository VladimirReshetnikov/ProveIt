import PacketIntersection
namespace GRHPort.PacketEdges
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)
open GRHPort.Scan GRHPort.Division GRHPort.VariableWord GRHPort.LinearWitness
open GRHPort.FactorEquivalence GRHPort.FactorWitness
open GRHPort.ExponentDescent GRHPort.PowerCriterion GRHPort.RootIndicator GRHPort.PacketIntersection
open scoped Fm
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
variable {n : Nat} {Γ : List (Fm PTm n)}
private abbrev one : PTm n := num 1
private theorem smallRem (a p : PTm n) (bd : Prf PRAAx Γ (le (succ a) p)) :
    Prf PRAAx Γ (R a p ≐ a) :=
  (witness a p zero a ((zero_add _).eqSymm.eqTrans (congrAdd (zero_mul _).eqSymm (.eqRefl _))) bd).andE₂

private theorem contradLT {x : PTm n} (h : Prf PRAAx Γ (le (succ x) x)) : Prf PRAAx Γ Fm.bot :=
  succ_ne_zero (((congrMonus (succ_eq_add_one _) (.eqRefl _)).eqTrans (add_monus' _ _)).eqSymm.eqTrans h)

/-- Every row before p-1 fails at exponent one. -/
theorem earlierRow (a s : PTm n) (early : Prf PRAAx Γ (le (succ a) (succ s))) :
    Prf PRAAx Γ (rootBit s a zero ≐ zero) := by
  let p := modulus s
  have bd := le_trans early (le_succ_self (succ s))
  have eq : Prf PRAAx Γ (R (a*D p a zero) p ≐ a) :=
    (cgR ((congrMul (.eqRefl _) (dZero p a)).eqTrans
      ((mul_comm _ _).eqTrans (one_mul _))) (.eqRefl _)).eqTrans (smallRem a p bd)
  apply eqb_of_ne
  apply Prf.impI
  have e := Prf.impE (divisorPowerEquivalence s a zero bd.wk).andE₂ Prf.hyp0
  have ha := eq.wk.eqSymm.eqTrans (rootOfDivisor s a zero bd.wk e)
  exact contradLT (le_congr (.eqRefl _) ha.eqSymm early.wk)

private theorem subSum {j : Nat} (σ : Env n j) (N s h : PTm n) :
    Syn.subst σ (indicatorSum N s h) = indicatorSum (Syn.subst σ N) (Syn.subst σ s) (Syn.subst σ h) := by
  change app _ _ = app _ _; congr 1; funext i
  rcases ((by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i) with e|e|e <;> subst i <;> rfl
private abbrev I : Fm PTm 2 :=
  let i : PTm 2 := Syn.var 0
  let s : PTm 2 := Syn.var 1
  le i (succ s) ⟶ indicatorSum i s zero ≐ zero
private theorem beforeLast (N s : PTm n) (bd : Prf PRAAx Γ (le N (succ s))) :
    Prf PRAAx Γ (indicatorSum N s zero ≐ zero) := by
  have p : Prf PRAAx [] I := by
    apply LeanProofs.IPRA.ind I (show I.QF from ⟨trivial,trivial⟩)
    · simp only [I,le,Fm.subst_imp,Fm.subst_eq,subSum,PTm.subst_monus,PTm.subst_zero,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.inst_one]
      exact .impI (sumZero _ _)
    · simp only [I,le,Fm.subst_imp,Fm.subst_eq,subSum,PTm.subst_monus,PTm.subst_zero,PTm.subst_succ,Syn.subst_var,Syn.repl_zero,repl_one]
      let i : PTm 2 := Syn.var 0
      let s : PTm 2 := Syn.var 1
      let C := le (succ i) (succ s)::[I]
      have e : Prf PRAAx C (le (succ i) (succ s)) := Prf.hyp0
      have ih := Prf.impE (show Prf PRAAx C I from Prf.hyp1) (le_trans (le_succ_self i) e)
      exact .impI ((sumNext bitSym i (pair s zero)).eqTrans
        ((congrAdd ih ((readBit _ _ _).eqTrans (earlierRow _ _ e))).eqTrans (zero_add _)))
  have out := LeanProofs.IPRA.inst (Γ := Γ) p (pair N s)
  simp only [I,le,Fm.subst_imp,Fm.subst_eq,subSum,PTm.subst_monus,PTm.subst_zero,PTm.subst_succ,Syn.subst_var] at out
  exact .impE out bd

theorem oneDegree (s : PTm n) : Prf PRAAx Γ (packet s zero ≐ one) := by
  have last := (indicatorRow (Γ := Γ) s (succ s) zero (le_refl _)).eqSymm.eqTrans (dividesCyclo s zero)
  exact (cycloFirstRootSum s zero).eqTrans ((sumNext bitSym (succ s) (pair s zero)).eqTrans
    ((congrAdd (beforeLast _ _ (le_refl _)) ((readBit _ _ _).eqTrans last)).eqTrans (zero_add _)))

/-- For every positive exponent the zero residue fails, at any base p>=2. -/
theorem zeroRow (s h : PTm n) : Prf PRAAx Γ (rootBit s zero h ≐ zero) := by
  let p := modulus s
  have b0 : Prf PRAAx Γ (minusResidue p zero ≐ zero) := by
    have reconstruct : Prf PRAAx Γ (p ≐ one*p+zero) :=
      (one_mul p).eqSymm.eqTrans (add_zero _).eqSymm
    exact (cgR (monus_zero p) (.eqRefl _)).eqTrans ((witness p p one zero reconstruct
      ((succ_monus_succ _ _).eqTrans (zero_le _))).andE₂)
  let b := minusResidue p zero
  have z : Prf PRAAx Γ (power b (succ h) ≐ zero) :=
    (powNext b h).eqTrans ((congrMul (.eqRefl _) b0).eqTrans (mul_zero _))
  have zr := (cgR z (Prf.eqRefl p)).eqTrans (smallRem zero p ((succ_monus_succ _ _).eqTrans (zero_le _)))
  exact eqb_of_ne (.impI (succ_ne_zero ((show Prf PRAAx (_::Γ) (val b (succ h) s ≐ one) from Prf.hyp0).eqSymm.eqTrans zr.wk)))

private abbrev K : Fm PTm 3 :=
  let j : PTm 3 := Syn.var 0
  let s : PTm 3 := Syn.var 1
  let h : PTm 3 := Syn.var 2
  le (indicatorSum (succ j) s h) j
private theorem bitBound (a b : PTm n) : Prf PRAAx Γ (le (eqb a b) one) := by
  refine .orE (eq_or_ne a b) ?_ ?_
  · exact le_congr (eqb_of_eq Prf.hyp0).eqSymm (.eqRefl _) (le_refl _)
  · exact le_congr (eqb_of_ne Prf.hyp0).eqSymm (.eqRefl _) (zero_le _)
private theorem nonzeroBudget (j s h : PTm n) : Prf PRAAx Γ (le (indicatorSum (succ j) s h) j) := by
  have p : Prf PRAAx [] K := by
    apply LeanProofs.IPRA.ind K trivial
    · simp only [K,le,Fm.subst_eq,subSum,PTm.subst_monus,PTm.subst_zero,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.inst_one,inst_two]
      have z := (sumNext (Γ := []) bitSym (zero : PTm 2) (pair (Syn.var 0) (Syn.var 1))).eqTrans
        ((congrAdd (sumZero _ _) ((readBit _ _ _).eqTrans (zeroRow _ _))).eqTrans (zero_add _))
      exact le_congr z.eqSymm (.eqRefl _) (le_refl _)
    · simp only [K,le,Fm.subst_eq,subSum,PTm.subst_monus,PTm.subst_zero,PTm.subst_succ,Syn.subst_var,Syn.repl_zero,repl_one,repl_two]
      let j : PTm 3 := Syn.var 0
      let s : PTm 3 := Syn.var 1
      let h : PTm 3 := Syn.var 2
      have ih : Prf PRAAx [K] K := Prf.hyp0
      have e := readBit (Γ := [K]) s (succ j) h
      have row := le_congr e.eqSymm (.eqRefl _) (bitBound _ _)
      have bd := le_trans (add_le_add_right _ ih) (add_le_add_left j row)
      exact le_congr (sumNext bitSym (succ j) (pair s h)).eqSymm (succ_eq_add_one j).eqSymm bd
  have out := LeanProofs.IPRA.inst (Γ := Γ) p (three j s h)
  simp only [K,le,Fm.subst_eq,subSum,PTm.subst_monus,PTm.subst_zero,PTm.subst_succ,Syn.subst_var] at out
  exact out

theorem packetNonzeroBudget (s h : PTm n) : Prf PRAAx Γ (le (packet s h) (succ s)) :=
  le_congr (cycloFirstRootSum s h).eqSymm (.eqRefl _) (nonzeroBudget (succ s) s h)
theorem binaryFirst (h : PTm n) : Prf PRAAx Γ (packet zero h ≐ one) :=
  le_antisymm (packetNonzeroBudget zero h) (positiveCycloFirst zero h)

#print axioms oneDegree
#print axioms packetNonzeroBudget
#print axioms binaryFirst
end GRHPort.PacketEdges
