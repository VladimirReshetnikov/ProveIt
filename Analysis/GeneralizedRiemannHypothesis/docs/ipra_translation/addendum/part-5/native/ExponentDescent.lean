import RootIndicator
namespace GRHPort.ExponentDescent
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus)
open GRHPort.Scan GRHPort.Division GRHPort.VariableWord
open scoped Fm
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
variable {n : Nat} {Γ : List (Fm PTm n)}
private abbrev one : PTm n := num 1
abbrev modulus (s : PTm n) := succ (succ s)
abbrev val (b i s : PTm n) := R (power b i) (modulus s)
abbrev root (b i s : PTm n) := val b i s ≐ one

private theorem cg2 (f : PR 2) {a b c d : PTm n}
    (e : Prf PRAAx Γ (a ≐ b)) (h : Prf PRAAx Γ (c ≐ d)) :
    Prf PRAAx Γ (app f (pair a c) ≐ app f (pair b d)) := by
  apply congrApp; intro i
  rcases (show i=0 ∨ i=1 by omega) with t|t <;> subst i <;> assumption

theorem expCongr (b s : PTm n) {i j : PTm n} (h : Prf PRAAx Γ (i ≐ j)) :
    Prf PRAAx Γ (val b i s ≐ val b j s) :=
  cgR (cg2 powR (.eqRefl b) h) (.eqRefl _)

theorem powNext (b i : PTm n) : Prf PRAAx Γ (power b (succ i) ≐ power b i * b) := by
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
  change app _ _ = app _ _; congr 1; funext j
  rcases (show j=0 ∨ j=1 by omega) with h|h <;> subst j <;> rfl

private theorem subPower {m : Nat} (σ : Env n m) (a b : PTm n) :
    Syn.subst σ (power a b) = power (Syn.subst σ a) (Syn.subst σ b) := sub2 σ _ _ _

private abbrev addInv : Fm PTm 3 :=
  let j : PTm 3 := Syn.var 0
  let i : PTm 3 := Syn.var 1
  let b : PTm 3 := Syn.var 2
  power b (i+j) ≐ power b i * power b j

/-- The literal exponent program satisfies the addition law in the object theory. -/
theorem powerAdd (b i j : PTm n) : Prf PRAAx Γ (power b (i+j) ≐ power b i * power b j) := by
  have full : Prf PRAAx [] addInv := by
    apply LeanProofs.IPRA.ind addInv trivial
    · simp only [addInv,Fm.subst_eq,subPower,PTm.subst_add,PTm.subst_mul,Syn.subst_var,Syn.inst_zero,Syn.inst_one,inst_two]
      let i : PTm 2 := Syn.var 0
      let b : PTm 2 := Syn.var 1
      exact (cg2 powR (.eqRefl b) (add_zero i)).eqTrans
        (((congrMul (.eqRefl (power b i)) (powerZ b)).eqTrans ((mul_comm _ _).eqTrans (one_mul _))).eqSymm)
    · simp only [addInv,Fm.subst_eq,subPower,PTm.subst_add,PTm.subst_mul,Syn.subst_var,Syn.repl_zero,repl_one,repl_two]
      let j : PTm 3 := Syn.var 0
      let i : PTm 3 := Syn.var 1
      let b : PTm 3 := Syn.var 2
      have ih : Prf PRAAx [addInv] (power b (i+j) ≐ power b i * power b j) := Prf.hyp0
      exact (cg2 powR (.eqRefl b) (add_succ i j)).eqTrans ((powNext b (i+j)).eqTrans
        ((congrMul ih (.eqRefl b)).eqTrans ((mul_assoc _ _ _).eqTrans
          (congrMul (.eqRefl _) (powNext b j).eqSymm))))
  have out := LeanProofs.IPRA.inst (Γ := Γ) full (three j i b)
  simp only [addInv,Fm.subst_eq,subPower,PTm.subst_add,PTm.subst_mul,Syn.subst_var] at out
  exact out

private theorem noMultiple (u c s : PTm n) :
    Prf PRAAx Γ (R (c*succ s+u) (succ s) ≐ R u (succ s)) := by
  let p := succ s
  have eu := euclidean (Γ := Γ) u s
  have id := (congrAdd (Prf.eqRefl (c*p)) eu.andE₁).eqTrans
    ((add_assoc _ _ _).eqSymm.eqTrans (congrAdd (add_mul _ _ _).eqSymm (.eqRefl _)))
  exact (divideWitness _ s (c+Q u p) (R u p) id eu.andE₂).andE₂

theorem mulReduce (a b s : PTm n) :
    Prf PRAAx Γ (R (a*b) (succ s) ≐ R (R a (succ s)*b) (succ s)) := by
  let p := succ s
  have eu := euclidean (Γ := Γ) a s
  have id := (congrMul eu.andE₁ (Prf.eqRefl b)).eqTrans ((add_mul _ _ _).eqTrans
    (congrAdd ((mul_assoc _ _ _).eqTrans
      ((congrMul (.eqRefl _) (mul_comm p b)).eqTrans (mul_assoc _ _ _).eqSymm)) (.eqRefl _)))
  exact (cgR id (Prf.eqRefl _)).eqTrans (noMultiple _ _ _)

/-- A root exponent may be added or removed, including for composite moduli. -/
theorem absorb (b i j s : PTm n) (e : Prf PRAAx Γ (root b i s)) :
    Prf PRAAx Γ (val b (i+j) s ≐ val b j s) :=
  (cgR (powerAdd b i j) (.eqRefl _)).eqTrans <|
    (mulReduce (power b i) (power b j) (succ s)).eqTrans <|
      cgR ((congrMul e (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _)

private theorem valZero (b s : PTm n) : Prf PRAAx Γ (root b zero s) := by
  let p := modulus s
  have bd : Prf PRAAx Γ (le (succ one) p) :=
    (succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _))
  have e : Prf PRAAx Γ (one ≐ zero*p+one) :=
    (zero_add one).eqSymm.eqTrans (congrAdd (zero_mul p).eqSymm (.eqRefl _))
  exact (cgR (powerZ b) (.eqRefl _)).eqTrans ((witness one p zero one e bd).andE₂)

private theorem subVal {m : Nat} (σ : Env n m) (b i s : PTm n) :
    Syn.subst σ (val b i s) = val (Syn.subst σ b) (Syn.subst σ i) (Syn.subst σ s) := by
  simp only [val,GRHPort.Division.R,Q,modulus,PTm.subst_monus,PTm.subst_mul,sub2,PTm.subst_succ]
private abbrev multInv : Fm PTm 4 :=
  let k : PTm 4 := Syn.var 0
  let e : PTm 4 := Syn.var 1
  let b : PTm 4 := Syn.var 2
  let s : PTm 4 := Syn.var 3
  root b e s ⟶ root b (e*k) s

theorem rootMultiple (b e k s : PTm n) (h : Prf PRAAx Γ (root b e s)) :
    Prf PRAAx Γ (root b (e*k) s) := by
  have full : Prf PRAAx [] multInv := by
    apply LeanProofs.IPRA.ind multInv (show multInv.QF from ⟨trivial,trivial⟩)
    · simp only [multInv,root,Fm.subst_imp,Fm.subst_eq,subVal,PTm.subst_mul,one,PTm.subst_num,Syn.subst_var,Syn.inst_zero,Syn.inst_one,inst_two,inst_three]
      exact .impI ((expCongr _ _ (mul_zero _)).eqTrans (valZero _ _))
    · simp only [multInv,root,Fm.subst_imp,Fm.subst_eq,subVal,PTm.subst_mul,one,PTm.subst_num,Syn.subst_var,Syn.repl_zero,repl_one,repl_two,repl_three]
      let k : PTm 4 := Syn.var 0
      let e : PTm 4 := Syn.var 1
      let b : PTm 4 := Syn.var 2
      let s : PTm 4 := Syn.var 3
      let A := root b e s
      have he : Prf PRAAx (A::[multInv]) A := Prf.hyp0
      have ih : Prf PRAAx (A::[multInv]) (root b (e*k) s) := .impE Prf.hyp1 he
      exact .impI ((expCongr b s (mul_succ e k)).eqTrans ((absorb b (e*k) e s ih).eqTrans he))
  have out := LeanProofs.IPRA.inst (Γ := Γ) full (env4 k e b s)
  simp only [multInv,root,Fm.subst_imp,Fm.subst_eq,subVal,PTm.subst_mul,one,PTm.subst_num,Syn.subst_var] at out
  exact .impE out h

/-- Object-level Euclidean step. The divisor is positive and the exponent
    is divided by the original exhaustive quotient program. -/
theorem euclideanExponent (b m v s : PTm n) (hv : Prf PRAAx Γ (root b (succ v) s)) :
    Prf PRAAx Γ (val b m s ≐ val b (R m (succ v)) s) := by
  let L := succ v
  let q := Q m L
  let r := R m L
  have decomp := (euclidean (Γ := Γ) m v).andE₁.eqTrans (congrAdd (mul_comm q L) (.eqRefl r))
  exact (expCongr b s decomp).eqTrans (absorb b (L*q) r s (rootMultiple b L q s hv))

/-- Equality of the common-root predicate and the gcd-root predicate under
    three explicit natural-number certificate equations. -/
theorem bezoutRoots (b m L d u v A B s : PTm n)
    (hm : Prf PRAAx Γ (m ≐ d*u)) (hL : Prf PRAAx Γ (L ≐ d*v))
    (hbez : Prf PRAAx Γ (m*A ≐ L*B+d)) :
    Prf PRAAx Γ (Fm.iff (root b m s ⋏ root b L s) (root b d s)) := by
  apply Prf.andI
  · let H := root b m s ⋏ root b L s
    have roots : Prf PRAAx (H::Γ) H := Prf.hyp0
    have left := rootMultiple b m A s roots.andE₁
    have right := rootMultiple b L B s roots.andE₂
    exact .impI (((absorb b (L*B) d s right).eqSymm.eqTrans
      (expCongr b s hbez.wk.eqSymm)).eqTrans left)
  · let H := root b d s
    have rootD : Prf PRAAx (H::Γ) H := Prf.hyp0
    exact .impI (.andI ((expCongr b s hm.wk).eqTrans (rootMultiple b d u s rootD))
      ((expCongr b s hL.wk).eqTrans (rootMultiple b d v s rootD)))

#print axioms powerAdd
#print axioms rootMultiple
#print axioms euclideanExponent
#print axioms bezoutRoots
end GRHPort.ExponentDescent
