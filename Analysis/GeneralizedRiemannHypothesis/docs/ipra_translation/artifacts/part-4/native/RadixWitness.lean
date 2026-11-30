import LinearTest
namespace GRHPort.RadixWitness
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus)
open GRHPort.Scan GRHPort.Division GRHPort.Horner
open scoped Fm
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
variable {n : Nat} {Γ : List (Fm PTm n)}
private abbrev one : PTm n := num 1
private abbrev step : PTm 3 := succ (Syn.var 1 * Syn.var 2)
abbrev repunit (p i : PTm n) := app (recDef (zero : PTm 1) step) (pair i p)

private theorem rz (p : PTm n) : Prf PRAAx Γ (repunit p zero ≐ zero) := by
  simpa only [PTm.subst_zero] using (rec_zero (Γ := Γ) (zero : PTm 1) step (fun _ => p))
private theorem rs (p i : PTm n) : Prf PRAAx Γ (repunit p (succ i) ≐ succ (repunit p i * p)) := by
  have z := rec_succ (Γ := Γ) (zero : PTm 1) step i (fun _ => p)
  simpa only [repunit,pair,push,step,PTm.subst_succ,PTm.subst_mul,Syn.subst_var,show (1 : Fin 3) = (0 : Fin 2).succ by decide,
    show (2 : Fin 3) = (0 : Fin 1).succ.succ by decide,Fin.cases_succ,Fin.cases_zero] using z
private theorem binaryCong (f : PR 2) {a b c d : PTm n} (h : Prf PRAAx Γ (a ≐ c)) (g : Prf PRAAx Γ (b ≐ d)) :
    Prf PRAAx Γ (app f (pair a b) ≐ app f (pair c d)) := by
  apply congrApp; intro j; rcases (show j=0 ∨ j=1 by omega) with e|e <;> subst j <;> assumption
private theorem subBinary {m : Nat} (σ : Env n m) (f : PR 2) (a b : PTm n) :
    Syn.subst σ (app f (pair a b)) = app f (pair (Syn.subst σ a) (Syn.subst σ b)) := by
  change app _ _ = app _ _; congr 1; funext i
  rcases ((by decide : ∀ i : Fin 2, i=0 ∨ i=1) i) with h|h <;> subst i <;> rfl
private theorem subR {m : Nat} (σ : Env n m) (a b : PTm n) :
    Syn.subst σ (repunit a b) = repunit (Syn.subst σ a) (Syn.subst σ b) := subBinary σ _ _ _
private theorem subP {m : Nat} (σ : Env n m) (a b : PTm n) :
    Syn.subst σ (power a b) = power (Syn.subst σ a) (Syn.subst σ b) := subBinary σ _ _ _
private theorem ps (b i : PTm n) : Prf PRAAx Γ (power b (succ i) ≐ power b i * b) := by
  let g : PR 3 := binary mulR (.proj 1) (.proj 2)
  let f : PR 2 := .prec (numeral 1) g
  have front (u : PTm n) : Prf PRAAx Γ (power b u ≐ app f (pair u b)) := by
    refine (PRA.comp f _ _).eqTrans (congrApp f ?_)
    intro j; rcases (show j=0 ∨ j=1 by omega) with e|e <;> subst j <;> exact PRA.proj _ _
  exact (front _).eqTrans <| (PRA.precSucc _ _ i (fun _ => b)).eqTrans <|
    (PRA.comp mulR _ _).eqTrans <| (mulRead _).eqTrans <|
      congrMul ((PRA.proj 1 _).eqTrans (front _).eqSymm) (PRA.proj 2 _)

private abbrev conc (p k i : PTm n) : Fm PTm n :=
    repunit p (k+i) ≐ repunit p k * power p i + repunit p i
private abbrev Conc : Fm PTm 3 := conc (Syn.var 1) (Syn.var 2) (Syn.var 0)

theorem concatenate (p k i : PTm n) : Prf PRAAx Γ (conc p k i) := by
  have all : Prf PRAAx [] Conc := by
    apply LeanProofs.IPRA.ind Conc trivial
    · simp only [Conc,conc,Fm.subst_eq,subR,subP,PTm.subst_mul,PTm.subst_add,Syn.subst_var,Syn.inst_zero,Syn.inst_one,inst_two]
      apply Prf.eqTrans (binaryCong _ (add_zero _) (.eqRefl _))
      apply Prf.eqSymm
      exact (congrAdd (congrMul (.eqRefl _) (powerZ _)) (rz _)).eqTrans
        ((add_zero _).eqTrans ((mul_comm _ _).eqTrans (one_mul _)))
    · simp only [Conc,conc,Fm.subst_eq,subR,subP,PTm.subst_mul,PTm.subst_add,Syn.subst_var,Syn.repl_zero,repl_one,repl_two]
      let i : PTm 3 := Syn.var 0
      let p : PTm 3 := Syn.var 1
      let k : PTm 3 := Syn.var 2
      have ih : Prf PRAAx [Conc] (conc p k i) := Prf.hyp0
      refine (binaryCong _ (add_succ _ _) (.eqRefl _)).eqTrans ((rs _ _).eqTrans ?_)
      refine (congrSucc ((congrMul ih (.eqRefl _)).eqTrans (add_mul _ _ _))).eqTrans ?_
      refine (add_succ _ _).eqSymm.eqTrans (congrAdd ?_ (rs _ _).eqSymm)
      exact (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (ps _ _).eqSymm)
  have out := LeanProofs.IPRA.inst (Γ := Γ) all (three i p k)
  simp only [Conc,conc,Fm.subst_eq,subR,subP,PTm.subst_mul,PTm.subst_add,Syn.subst_var] at out
  exact out

private abbrev size (p j : PTm n) := le (succ (repunit p j)) (power p j)
private abbrev Size : Fm PTm 2 := size (succ (succ (Syn.var 1))) (Syn.var 0)
private theorem plusTwo (a : PTm n) : Prf PRAAx Γ (a + num 2 ≐ succ (succ a)) :=
  (add_succ _ _).eqTrans (congrSucc ((add_succ _ _).eqTrans (congrSucc (add_zero _))))
theorem repunitFits (s j : PTm n) : Prf PRAAx Γ (size (succ (succ s)) j) := by
  have all : Prf PRAAx [] Size := by
    apply LeanProofs.IPRA.ind Size trivial
    · simp only [Size,size,le,Fm.subst_eq,subR,subP,PTm.subst_monus,PTm.subst_zero,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.inst_one]
      exact le_congr (congrSucc (rz _)).eqSymm (powerZ _).eqSymm (le_refl _)
    · simp only [Size,size,le,Fm.subst_eq,subR,subP,PTm.subst_monus,PTm.subst_zero,PTm.subst_succ,Syn.subst_var,Syn.repl_zero,repl_one]
      let s : PTm 2 := Syn.var 1
      let i : PTm 2 := Syn.var 0
      let p := succ (succ s)
      have ih : Prf PRAAx [Size] (size p i) := Prf.hyp0
      have bnd : Prf PRAAx [Size] (le (num 2) p) := (succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _))
      have small := le_congr (plusTwo _) (succ_mul _ _).eqSymm (add_le_add_left (repunit p i * p) bnd)
      exact le_congr (congrSucc (rs _ _)).eqSymm (ps _ _).eqSymm (le_trans small (mul_le_mul_right p ih))
  have out := LeanProofs.IPRA.inst (Γ := Γ) all (pair j s)
  simp only [Size,size,le,Fm.subst_eq,subR,subP,PTm.subst_monus,PTm.subst_zero,PTm.subst_succ,Syn.subst_var] at out
  exact out

/-- The explicit quotient 1+X+...+X^h fits the source word range and
the original monic coefficient decoder returns one at every index j<=h. -/
theorem repunitCoefficient (s h j : PTm n) (inRange : Prf PRAAx Γ (le j h)) :
    Prf PRAAx Γ (C (succ (succ s)) h (repunit (succ (succ s)) h) j ≐ one) := by
  let p := succ (succ s)
  refine .orE (lt_or_eq_of_le inRange) ?_ ?_
  · have inside : Prf PRAAx (lt j h :: Γ) (le (succ j) h) := Prf.hyp0
    let u := monus h (succ j)
    have pos : Prf PRAAx (lt j h :: Γ) (h ≐ succ u+j) :=
      (eq_add_of_le inside).eqTrans ((add_comm _ _).eqTrans ((add_succ _ _).eqTrans (succ_add _ _).eqSymm))
    have dec := (binaryCong _ pos (Prf.eqRefl p)).eqTrans ((concatenate p (succ u) j).eqTrans
      (congrAdd (congrMul ((rs _ _).eqTrans (succ_eq_add_one _)) (.eqRefl _)) (.eqRefl _)))
    have first := (witness _ _ _ _ dec (repunitFits _ _)).andE₁
    have low : Prf PRAAx (lt j h::Γ) (le (succ one) p) := (succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _))
    have second := (witness (repunit p u*p+one) p (repunit p u) one (Prf.eqRefl _) low).andE₂
    exact (coefficientBelow _ _ _ _ inside).eqTrans
      ((congrMonus first (congrMul (binaryCong quotientR first (.eqRefl _)) (.eqRefl _))).eqTrans second)
  · have g : Prf PRAAx ((j ≐ h)::Γ) (C p h (repunit p h) j ≐ C p h (repunit p h) h) := by
      apply congrApp; intro t
      rcases ((by decide : ∀ t : Fin 4, t=0 ∨ t=1 ∨ t=2 ∨ t=3) t) with e|e|e|e <;> subst t <;> first | exact .eqRefl _ | exact Prf.hyp0
    exact g.eqTrans (coefficientLeading _ _ _)

/-- All nonleading positive coefficients of the reduced cyclotomic word. -/
theorem cycloInterior (s d j : PTm n) (inside : Prf PRAAx Γ (le (succ (succ j)) d)) :
    Prf PRAAx Γ (C (succ (succ s)) d (succ s) (succ j) ≐ zero) := by
  let p := succ (succ s)
  have floor : Prf PRAAx Γ (le one (power p j)) :=
    le_trans ((succ_monus_succ _ _).eqTrans (zero_le _)) (repunitFits s j)
  have big := le_congr (one_mul p) (ps p j).eqSymm (mul_le_mul_right p floor)
  have q := (witness (succ s) (power p (succ j)) zero (succ s) ((zero_add _).eqSymm.eqTrans
      (congrAdd (zero_mul _).eqSymm (.eqRefl _))) big).andE₁
  exact (coefficientBelow _ _ _ _ inside).eqTrans ((congrMonus q (.eqRefl _)).eqTrans (zero_monus _))

#print axioms concatenate
#print axioms repunitFits
#print axioms repunitCoefficient
#print axioms cycloInterior
end GRHPort.RadixWitness
