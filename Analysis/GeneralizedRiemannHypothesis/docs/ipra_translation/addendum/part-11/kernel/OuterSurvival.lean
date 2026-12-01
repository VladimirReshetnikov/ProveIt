import CarryBudget

namespace GRHPort.OuterSurvival
open_ipra exports
open LeanProofs.IPRA.Common LeanProofs.IPRA.Division
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open GRHPort.Scan GRHPort.CarryBudget GRHPort.PolynomialMasks GRHPort.PacketKronecker GRHPort.Kronecker
set_option maxRecDepth 26000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
variable {n : Nat} {Γ : List (Fm PTm n)}

private abbrev modulus (t : PTm n) := succ (succ t)
def readsHit (p f a D c : PTm n) := app divides (five p f a D c)
@[simp] private theorem subHit {r : Nat} (σ : Fin n → PTm r) (p f a D c : PTm n) :
    Syn.subst σ (readsHit p f a D c) = readsHit (Syn.subst σ p) (Syn.subst σ f) (Syn.subst σ a)
    (Syn.subst σ D) (Syn.subst σ c) := by
  change app _ _ = app _ _; congr 1; funext i; fin_cases i <;> rfl

abbrev hit (t label state : PTm n) : Fm PTm n :=
  readsHit (modulus t) (fstT label) (sndT label) (fstT state) (sndT state) ≐ one

private theorem changeState {t l z w D c : PTm n}
    (de : Γ ⊢[PRAAx] fstT z ≐ D) (ce : Γ ⊢[PRAAx] sndT z ≐ c)
    (h : Γ ⊢[PRAAx] readsHit (modulus t) (fstT l) (sndT l) D c ≐ w) :
    Γ ⊢[PRAAx] readsHit (modulus t) (fstT l) (sndT l) (fstT z) (sndT z) ≐ w := by
  refine Prf.eqTrans ?_ h
  apply congrApp; intro i; fin_cases i <;> first | exact de | exact ce | exact .eqRefl _

/-- A row of a finite trace either leaves the state equal or records the source
    mask for the removed factor, its actual returned quotient and one Bezout row. -/
def move (t old later state next witness : PTm n) : Fm PTm n :=
  let D := fstT state; let c := sndT state; let p := modulus t
  let f := fstT old; let a := sndT old; let e := fstT later; let b := sndT later
  let K := horizon D; let B := succ (price K p+num 4)
  let W := fun z : PTm n => narrow z p B (succ D)
  let u := W (fstT witness); let v := W (sndT witness)
  let row := digitMatches (u*promote p f a B K + v*promote p e b B K) one B p K
  (next ≐ state) ⋎ ((next ≐ pairT (monus D f) (quotientWord p f a D c)) ⋏
    (hit t old state ⋏ row))

theorem moveKeeps {t old later state next witness : PTm n}
    (ih : Γ ⊢[PRAAx] hit t later state) (trace : Γ ⊢[PRAAx] move t old later state next witness) :
    Γ ⊢[PRAAx] hit t later next := by
  refine .orE trace ?_ ?_
  · exact changeState (congrFst Prf.hyp0) (congrSnd Prf.hyp0) ih.wk
  · let d := monus (fstT state) (fstT old)
    let w := quotientWord (modulus t) (fstT old) (sndT old) (fstT state) (sndT state)
    let k := horizon (fstT state); let b := succ (price k (modulus t)+num 4)
    let W := fun z : PTm n => narrow z (modulus t) b (succ (fstT state))
    let row := digitMatches (W (fstT witness)*promote (modulus t) (fstT old) (sndT old) b k +
      W (sndT witness)*promote (modulus t) (fstT later) (sndT later) b k) one b (modulus t) k
    let Δ := ((next ≐ pairT d w) ⋏ (hit t old state ⋏ row)) :: Γ
    have ev : Δ ⊢[PRAAx] (next ≐ pairT d w) ⋏ (hit t old state ⋏ row) := Prf.hyp0
    have ok := markedTransfer (Γ:=Δ) t (fstT state) (sndT state) (fstT old) (sndT old)
      (fstT later) (sndT later) (fstT witness) (sndT witness)
    have kept := Prf.impE (Prf.impE (Prf.impE ok ev.andE₂.andE₁) ih.wk) ev.andE₂.andE₂
    exact changeState ((congrFst ev.andE₁).eqTrans (fst_pair _ _)) ((congrSnd ev.andE₁).eqTrans (snd_pair _ _)) kept

/-- state, labels and witnesses are actual fixed primitive-recursive binary terms.
    The parameter datum may include a separate fixed future label index. -/
def allMoves (state labels witnesses : PTm 2) (t x l j : PTm n) : Fm PTm n :=
  let X := Syn.shift x; let I : PTm (n+1) := var 0
  Fm.all (lt I (Syn.shift j) ⟶ move (Syn.shift t) (inst2 labels I X) (Syn.shift l)
    (inst2 state I X) (inst2 state (succ I) X) (inst2 witnesses I X))

theorem survivor (state labels witnesses : PTm 2) (t x l j : PTm n)
    (start : Γ ⊢[PRAAx] hit t l (inst2 state zero x))
    (rows : Γ ⊢[PRAAx] allMoves state labels witnesses t x l j) :
    Γ ⊢[PRAAx] hit t l (inst2 state j x) := by
  let invariant : Fm PTm (n+1) := hit (Syn.shift t) (Syn.shift l) (inst2 state (var 0) (Syn.shift x))
  have iter : Γ ⊢[PRAAx] invariant.subst (Syn.inst j) := by
    apply qfIndUpTo j (P:=invariant) trivial
    · simpa only [invariant,hit,Fm.subst_eq,subHit,modulus,PTm.subst_succ,PTm.subst_zero,one,
        subst_fstT,subst_sndT,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using start
    · simp only [invariant,hit,Fm.subst_eq,subHit,modulus,PTm.subst_succ,PTm.subst_zero,one,
        subst_fstT,subst_sndT,subst_inst2,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      apply Prf.impI
      exact moveKeeps (old:=inst2 labels (var 0) (Syn.shift x)) (witness:=inst2 witnesses (var 0) (Syn.shift x))
        (t:=Syn.shift t) (later:=Syn.shift l) (state:=inst2 state (var 0) (Syn.shift x))
        Prf.hyp1 (Prf.impE rows.allOpen.wk.wk Prf.hyp0)
  simpa only [invariant,hit,Fm.subst_eq,subHit,modulus,PTm.subst_succ,PTm.subst_zero,one,
    subst_fstT,subst_sndT,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using iter

abbrev closure (state labels witnesses : PTm 2) : Fm PTm 4 :=
  hit (var 0) (var 2) (inst2 state zero (var 1)) ⟶ allMoves state labels witnesses (var 0) (var 1) (var 2) (var 3) ⟶
    hit (var 0) (var 2) (inst2 state (var 3) (var 1))

theorem survivorClosed (state labels witnesses : PTm 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4 (closure state labels witnesses) := by
  apply closeUniv
  apply Prf.impI; apply Prf.impI
  exact survivor state labels witnesses _ _ _ _ Prf.hyp1 Prf.hyp0

#print axioms survivorClosed
end GRHPort.OuterSurvival

namespace GRHPort.OuterSurvival
open_ipra exports
open LeanProofs.IPRA.Common
open GRHPort.Scan GRHPort.PolynomialMasks
set_option maxRecDepth 26000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
variable {n : Nat} {Γ : List (Fm PTm n)}

def charge (t label state next weight : PTm n) : Fm PTm n :=
  let D := fstT state; let c := sndT state; let f := fstT label; let a := sndT label
  ((next ≐ state) ⋏ (weight ≐ zero)) ⋎ (hit t label state ⋏
    ((next ≐ pairT (monus D f) (quotientWord (modulus t) f a D c)) ⋏ (weight ≐ f)))

private theorem localCharge {t label state next weight : PTm n} (row : Γ ⊢[PRAAx] charge t label state next weight) :
    Γ ⊢[PRAAx] weight+fstT next ≐ fstT state := by
  let f := fstT label; let a := sndT label; let D := fstT state; let c := sndT state
  let d := monus D f; let q := quotientWord (modulus t) f a D c
  refine .orE row ?_ ?_
  · let Δ := ((next ≐ state) ⋏ (weight ≐ zero))::Γ
    have e : Δ ⊢[PRAAx] (next ≐ state) ⋏ (weight ≐ zero) := Prf.hyp0
    exact (congrAdd e.andE₂ (congrFst e.andE₁)).eqTrans (zero_add _)
  · let Δ := (hit t label state ⋏ ((next ≐ pairT d q) ⋏ (weight ≐ f))) :: Γ
    have e : Δ ⊢[PRAAx] hit t label state ⋏ ((next ≐ pairT d q) ⋏ (weight ≐ f)) := Prf.hyp0
    have deg := (divideElim _ _ _ _ _ e.andE₁).andE₁
    exact (congrAdd e.andE₂.andE₂ ((congrFst e.andE₂.andE₁).eqTrans (fst_pair _ _))).eqTrans (eq_add_of_le deg).eqSymm

def allCharges (state labels weights : PTm 2) (t x j : PTm n) : Fm PTm n :=
  let X := Syn.shift x; let I : PTm (n+1) := var 0
  Fm.all (lt I (Syn.shift j) ⟶ charge (Syn.shift t) (inst2 labels I X)
    (inst2 state I X) (inst2 state (succ I) X) (inst2 weights I X))

theorem budget (state labels weights : PTm 2) (t x j : PTm n)
    (rows : Γ ⊢[PRAAx] allCharges state labels weights t x j) :
    Γ ⊢[PRAAx] ap2 (sumF weights) j x + fstT (inst2 state j x) ≐ fstT (inst2 state zero x) := by
  let X := Syn.shift x; let I : PTm (n+1) := var 0
  let invariant : Fm PTm (n+1) := ap2 (sumF weights) I X + fstT (inst2 state I X) ≐ fstT (inst2 state zero X)
  have iter : Γ ⊢[PRAAx] invariant.subst (Syn.inst j) := by
    apply qfIndUpTo j (P:=invariant) trivial
    · simp only [invariant,I,X,Fm.subst_eq,PTm.subst_add,PTm.subst_zero,subst_fstT,subst_inst2,
        subst_ap2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact (congrAdd (sum_zero _ _) (.eqRefl _)).eqTrans (zero_add _)
    · simp only [invariant,I,X,Fm.subst_eq,PTm.subst_add,PTm.subst_zero,subst_fstT,subst_inst2,
        subst_ap2,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      apply Prf.impI
      let Δ := lt I (Syn.shift j)::invariant::Γ.map Fm.shift
      have row : Δ ⊢[PRAAx] charge (Syn.shift t) (inst2 labels I X) (inst2 state I X)
        (inst2 state (succ I) X) (inst2 weights I X) := Prf.impE rows.allOpen.wk.wk Prf.hyp0
      have consume := localCharge row
      exact (congrAdd (sum_succ' weights I X) (.eqRefl _)).eqTrans ((add_assoc _ _ _).eqTrans
        ((congrAdd (.eqRefl _) consume).eqTrans Prf.hyp1))
  simpa only [invariant,I,X,Fm.subst_eq,PTm.subst_add,PTm.subst_zero,subst_fstT,subst_inst2,
    subst_ap2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using iter

abbrev amount (state labels weights : PTm 2) : Fm PTm 3 :=
  allCharges state labels weights (var 0) (var 1) (var 2) ⟶
    (ap2 (sumF weights) (var 2) (var 1) + fstT (inst2 state (var 2) (var 1)) ≐ fstT (inst2 state zero (var 1)))

theorem budgetClosed (state labels weights : PTm 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3 (amount state labels weights) := by
  apply closeUniv; apply Prf.impI
  exact budget state labels weights _ _ _ Prf.hyp0

#print axioms budgetClosed
end GRHPort.OuterSurvival
