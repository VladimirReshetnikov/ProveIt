import FactorWitness
namespace GRHPort.VariableWord
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)
open GRHPort.Scan GRHPort.Division GRHPort.Horner GRHPort.RadixWitness
open scoped Fm
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
variable {n : Nat} {Γ : List (Fm PTm n)}
private abbrev one : PTm n := num 1
abbrev base (s : PTm n) := succ (succ s)
abbrev digit (w p j : PTm n) := R (Q w (power p j)) p
private theorem cg2 (f : PR 2) {a b c d : PTm n} (h : Prf PRAAx Γ (a ≐ c)) (g : Prf PRAAx Γ (b ≐ d)) :
    Prf PRAAx Γ (app f (pair a b) ≐ app f (pair c d)) := by
  apply congrApp; intro j; rcases (show j=0 ∨ j=1 by omega) with e|e <;> subst j <;> assumption
theorem cgR {a b c d : PTm n} (h : Prf PRAAx Γ (a ≐ c)) (g : Prf PRAAx Γ (b ≐ d)) :
    Prf PRAAx Γ (R a b ≐ R c d) := congrMonus h (congrMul (cg2 quotientR h g) g)
private theorem sub2 {m : Nat} (σ : Env n m) (f : PR 2) (a b : PTm n) :
    Syn.subst σ (app f (pair a b)) = app f (pair (Syn.subst σ a) (Syn.subst σ b)) := by
  change app _ _ = app _ _; congr 1; funext i
  rcases ((by decide : ∀ i : Fin 2, i=0 ∨ i=1) i) with h|h <;> subst i <;> rfl
private theorem subQ {m : Nat} (σ : Env n m) (a b : PTm n) :
    Syn.subst σ (Q a b) = Q (Syn.subst σ a) (Syn.subst σ b) := sub2 σ _ _ _
private theorem subR {m : Nat} (σ : Env n m) (a b : PTm n) :
    Syn.subst σ (R a b) = R (Syn.subst σ a) (Syn.subst σ b) := by simp only [GRHPort.Division.R,PTm.subst_monus,PTm.subst_mul,subQ]
private theorem subP {m : Nat} (σ : Env n m) (a b : PTm n) :
    Syn.subst σ (power a b) = power (Syn.subst σ a) (Syn.subst σ b) := sub2 σ _ _ _
private theorem subDigit {m : Nat} (σ : Env n m) (a b j : PTm n) :
    Syn.subst σ (digit a b j) = digit (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ j) := by
  simp only [digit,subR,subQ,subP]
private theorem ps (b i : PTm n) : Prf PRAAx Γ (power b (succ i) ≐ power b i * b) := by
  let g : PR 3 := binary mulR (.proj 1) (.proj 2)
  let f : PR 2 := .prec (numeral 1) g
  have front (u : PTm n) : Prf PRAAx Γ (power b u ≐ app f (pair u b)) := by
    refine (PRA.comp f _ _).eqTrans (congrApp f ?_)
    intro j; rcases (show j=0 ∨ j=1 by omega) with e|e <;> subst j <;> exact PRA.proj _ _
  exact (front _).eqTrans <| (PRA.precSucc _ _ i (fun _ => b)).eqTrans <|
    (PRA.comp mulR _ _).eqTrans <| (mulRead _).eqTrans <|
      congrMul ((PRA.proj 1 _).eqTrans (front _).eqSymm) (PRA.proj 2 _)
private theorem sle {a b : PTm n} (h : Prf PRAAx Γ (le a b)) : Prf PRAAx Γ (le (succ a) (succ b)) := (succ_monus_succ _ _).eqTrans h
private theorem remZero (c b : PTm n) (pos : Prf PRAAx Γ (le one b)) : Prf PRAAx Γ (R (c*b) b ≐ zero) :=
  (witness _ b c zero (add_zero _).eqSymm pos).andE₂
private theorem euclidPos (w p : PTm n) (pos : Prf PRAAx Γ (le one p)) :
    Prf PRAAx Γ ((w ≐ Q w p*p + R w p) ⋏ le (succ (R w p)) p) := by
  refine .orE (zero_or_succ p) ?_ ?_
  · exact succ_ne_zero' _ ((monus_zero _).eqSymm.eqTrans (le_congr (.eqRefl _) Prf.hyp0 pos.wk))
  · have e : Prf PRAAx ((p ≐ succ (pred p))::Γ) (p ≐ succ (pred p)) := Prf.hyp0
    have old := euclidean (Γ := (p ≐ succ (pred p))::Γ) w (pred p)
    have qe := cg2 quotientR (Prf.eqRefl w) e
    have re := cgR (Prf.eqRefl w) e
    exact .andI (old.andE₁.eqTrans (congrAdd (congrMul qe e) re).eqSymm) (le_congr (congrSucc re).eqSymm e.eqSymm old.andE₂)

private theorem packedBound (w m p d : PTm n) (lt : Prf PRAAx Γ (le (succ w) m)) (small : Prf PRAAx Γ (le (succ d) p)) :
    Prf PRAAx Γ (le (succ (w*p+d)) (m*p)) := by
  have a := le_congr (add_succ _ _) (succ_mul _ _).eqSymm (add_le_add_left (w*p) small)
  exact le_trans a (mul_le_mul_right p lt)

theorem shiftDigit (w s j d : PTm n) (small : Prf PRAAx Γ (le (succ d) (base s))) :
    Prf PRAAx Γ (digit (w*base s+d) (base s) (succ j) ≐ digit w (base s) j) := by
  let p := base s
  let P := power p j
  let q := Q w P
  let r := R w P
  have pos : Prf PRAAx Γ (le one P) := le_trans (sle (zero_le _)) (repunitFits s j)
  have e := euclidPos (Γ := Γ) w P pos
  have form : Prf PRAAx Γ (w*p+d ≐ q*power p (succ j) + (r*p+d)) :=
    (congrAdd ((congrMul e.andE₁ (.eqRefl _)).eqTrans (add_mul _ _ _)) (.eqRefl _)).eqTrans
      ((add_assoc _ _ _).eqTrans (congrAdd ((mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (ps _ _).eqSymm)) (.eqRefl _)))
  have low := le_congr (.eqRefl _) (ps _ _).eqSymm (packedBound r P p d e.andE₂ small)
  exact cgR (witness _ _ _ _ form low).andE₁ (.eqRefl _)

abbrev complement (a p : PTm n) := R (monus p (R a p)) p

/-- Adding the canonical modular negative gives zero remainder. -/
theorem complementCancels (z s : PTm n) :
    Prf PRAAx Γ (R (z+complement z (succ s)) (succ s) ≐ zero) := by
  let p := succ s
  let r := R z p
  let c := monus p r
  let q := Q z p
  have E := euclidean (Γ := Γ) z s
  have pos : Prf PRAAx Γ (le one p) := sle (zero_le s)
  refine .orE (zero_or_succ r) ?_ ?_
  · let Δ := (r ≐ zero)::Γ
    have zz : Prf PRAAx Δ (r ≐ zero) := Prf.hyp0
    have cc : Prf PRAAx Δ (c ≐ p) := (congrMonus (.eqRefl _) zz).eqTrans (monus_zero _)
    have cp := (cgR cc (.eqRefl _)).eqTrans (divideWitness (Γ := Δ) p s one zero ((one_mul _).eqSymm.eqTrans (add_zero _).eqSymm) pos.wk).andE₂
    have val := E.andE₁.wk.eqTrans ((congrAdd (.eqRefl _) zz).eqTrans (add_zero _))
    exact (cgR ((congrAdd val cp).eqTrans (add_zero _)) (.eqRefl _)).eqTrans (remZero _ _ pos.wk)
  · let Δ := (r ≐ succ (pred r))::Γ
    have nz : Prf PRAAx Δ (r ≐ succ (pred r)) := Prf.hyp0
    have rel := eq_add_of_le (le_trans (le_succ_self r) E.andE₂)
    have lt : Prf PRAAx Δ (le (succ c) p) := by
      have rpos := le_congr (.eqRefl _) nz.eqSymm (sle (zero_le (pred r)))
      exact le_congr (succ_eq_add_one _).eqSymm ((add_comm _ _).eqTrans rel.wk.eqSymm) (add_le_add_left c rpos)
    have cp := (witness (Γ := Δ) c p zero c ((zero_add _).eqSymm.eqTrans (congrAdd (zero_mul _).eqSymm (.eqRefl _))) lt).andE₂
    have val := (congrAdd E.andE₁.wk cp).eqTrans ((add_assoc _ _ _).eqTrans ((congrAdd (.eqRefl _) rel.wk.eqSymm).eqTrans (succ_mul _ _).eqSymm))
    exact (cgR val (.eqRefl _)).eqTrans (remZero _ _ pos.wk)

private abbrev ds : PTm 4 := complement (Syn.var 3 * Syn.var 1) (Syn.var 2)
abbrev D (p a t : PTm n) := app (recDef (one : PTm 2) ds) (three t p a)
private theorem sub3 {m : Nat} (σ : Env n m) (f : PR 3) (a b c : PTm n) :
    Syn.subst σ (app f (three a b c)) = app f (three (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ c)) := by
  change app _ _ = app _ _; congr 1; funext i
  rcases ((by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i) with h|h|h <;> subst i <;> rfl
private theorem subD {m : Nat} (σ : Env n m) (p a t : PTm n) :
    Syn.subst σ (D p a t) = D (Syn.subst σ p) (Syn.subst σ a) (Syn.subst σ t) := sub3 σ _ _ _ _
theorem dZero (p a : PTm n) : Prf PRAAx Γ (D p a zero ≐ one) := by
  simpa only [one,PTm.subst_num] using (rec_zero (Γ := Γ) (one : PTm 2) ds (pair p a))
theorem dNext (p a t : PTm n) : Prf PRAAx Γ (D p a (succ t) ≐ complement (a*D p a t) p) := by
  have eq := rec_succ (Γ := Γ) (one : PTm 2) ds t (pair p a)
  simpa only [D,three,pair,push,ds,complement,GRHPort.Division.R,subQ,PTm.subst_monus,PTm.subst_mul,Syn.subst_var,
    show (1 : Fin 4) = (0 : Fin 3).succ by decide,show (2 : Fin 4) = (0 : Fin 2).succ.succ by decide,
    show (3 : Fin 4) = (0 : Fin 1).succ.succ.succ by decide,Fin.cases_succ,Fin.cases_zero] using eq

private abbrev ws : PTm 4 := Syn.var 1 * Syn.var 2 + D (Syn.var 2) (Syn.var 3) (succ (Syn.var 0))
abbrev W (p a h : PTm n) := app (recDef (zero : PTm 2) ws) (three h p a)
private theorem subW {m : Nat} (σ : Env n m) (p a t : PTm n) :
    Syn.subst σ (W p a t) = W (Syn.subst σ p) (Syn.subst σ a) (Syn.subst σ t) := sub3 σ _ _ _ _
theorem wZero (p a : PTm n) : Prf PRAAx Γ (W p a zero ≐ zero) := by
  simpa only [PTm.subst_zero] using (rec_zero (Γ := Γ) (zero : PTm 2) ws (pair p a))
theorem wNext (p a t : PTm n) : Prf PRAAx Γ (W p a (succ t) ≐ W p a t*p + D p a (succ t)) := by
  have eq := rec_succ (Γ := Γ) (zero : PTm 2) ws t (pair p a)
  simpa only [W,three,pair,push,ws,subD,PTm.subst_add,PTm.subst_succ,PTm.subst_mul,Syn.subst_var,
    show (1 : Fin 4) = (0 : Fin 3).succ by decide,show (2 : Fin 4) = (0 : Fin 2).succ.succ by decide,
    show (3 : Fin 4) = (0 : Fin 1).succ.succ.succ by decide,Fin.cases_succ,Fin.cases_zero] using eq
private theorem change3 (f : PR 3) (p a : PTm n) {i j : PTm n} (eq : Prf PRAAx Γ (i ≐ j)) :
    Prf PRAAx Γ (app f (three i p a) ≐ app f (three j p a)) := congrApp _ (fun t => Fin.cases eq (fun _ => .eqRefl _) t)

theorem dBound (s a t : PTm n) : Prf PRAAx Γ (le (succ (D (base s) a t)) (base s)) := by
  let p := base s
  refine .orE (zero_or_succ t) ?_ ?_
  · exact le_congr (congrSucc ((change3 _ _ _ Prf.hyp0).eqTrans (dZero p a))).eqSymm (.eqRefl _) (sle (sle (zero_le _)))
  · have e := (change3 _ p a (show Prf PRAAx ((t ≐ succ (pred t))::Γ) (t ≐ succ (pred t)) from Prf.hyp0)).eqTrans (dNext p a _)
    exact le_congr (congrSucc e).eqSymm (.eqRefl _) (euclidean _ (succ s)).andE₂

private abbrev Fit : Fm PTm 3 := le (succ (W (base (Syn.var 1)) (Syn.var 2) (Syn.var 0))) (power (base (Syn.var 1)) (Syn.var 0))
theorem wordFits (s a h : PTm n) : Prf PRAAx Γ (le (succ (W (base s) a h)) (power (base s) h)) := by
  have all : Prf PRAAx [] Fit := by
    apply LeanProofs.IPRA.ind Fit trivial
    · simp only [Fit,base,le,Fm.subst_eq,subW,subP,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,Syn.subst_var,Syn.inst_zero,Syn.inst_one,inst_two]
      exact le_congr (congrSucc (wZero _ _)).eqSymm (powerZ _).eqSymm (le_refl _)
    · simp only [Fit,base,le,Fm.subst_eq,subW,subP,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,Syn.subst_var,Syn.repl_zero,repl_one,repl_two]
      exact le_congr (congrSucc (wNext _ _ _)).eqSymm (ps _ _).eqSymm (packedBound _ _ _ _ (show Prf PRAAx [Fit] Fit from Prf.hyp0) (dBound _ _ _))
  have out := LeanProofs.IPRA.inst (Γ := Γ) all (three h s a)
  simp only [Fit,base,le,Fm.subst_eq,subW,subP,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,Syn.subst_var] at out
  exact out

private theorem digitCg {w w' : PTm n} (p j : PTm n) (e : Prf PRAAx Γ (w ≐ w')) : Prf PRAAx Γ (digit w p j ≐ digit w' p j) :=
  cgR (cg2 quotientR e (.eqRefl _)) (.eqRefl _)
private theorem digitZero (w p : PTm n) : Prf PRAAx Γ (digit w p zero ≐ R w p) := by
  have q := (divideWitness (Γ := Γ) w zero w zero (((mul_comm _ _).eqTrans (one_mul _)).eqSymm.eqTrans (add_zero _).eqSymm) (le_refl _)).andE₁
  exact cgR ((cg2 quotientR (.eqRefl _) (powerZ _)).eqTrans q) (.eqRefl _)

private abbrev diag (s a u j : PTm n) : Fm PTm n := digit (W (base s) a (succ u + j)) (base s) j ≐ D (base s) a (succ u)
private abbrev Diag : Fm PTm 4 := diag (Syn.var 1) (Syn.var 2) (Syn.var 3) (Syn.var 0)
theorem diagonal (s a u j : PTm n) : Prf PRAAx Γ (diag s a u j) := by
  have all : Prf PRAAx [] Diag := by
    apply LeanProofs.IPRA.ind Diag trivial
    · simp only [Diag,diag,base,Fm.subst_eq,subD,subW,subDigit,PTm.subst_succ,PTm.subst_add,Syn.subst_var,Syn.inst_zero,Syn.inst_one,inst_two,inst_three]
      let p := base (Syn.var 0 : PTm 3)
      let a : PTm 3 := Syn.var 1
      let u : PTm 3 := Syn.var 2
      exact (digitZero _ _).eqTrans ((cgR ((change3 _ p a (add_zero _)).eqTrans (wNext p a u)) (.eqRefl _)).eqTrans
        (witness _ p (W p a u) (D p a (succ u)) (.eqRefl _) (dBound _ _ _)).andE₂)
    · simp only [Diag,diag,base,Fm.subst_eq,subD,subW,subDigit,PTm.subst_succ,PTm.subst_add,Syn.subst_var,Syn.repl_zero,repl_one,repl_two,repl_three]
      let p := base (Syn.var 1 : PTm 4)
      let a : PTm 4 := Syn.var 2
      let u : PTm 4 := Syn.var 3
      let j : PTm 4 := Syn.var 0
      exact (digitCg p (succ j) ((change3 _ p a (add_succ _ _)).eqTrans (wNext p a _))).eqTrans
        ((shiftDigit _ _ _ _ (dBound _ _ _)).eqTrans (show Prf PRAAx [Diag] Diag from Prf.hyp0))
  have out := LeanProofs.IPRA.inst (Γ := Γ) all (env4 j s a u)
  simp only [Diag,diag,base,Fm.subst_eq,subD,subW,subDigit,PTm.subst_succ,PTm.subst_add,Syn.subst_var] at out
  exact out

private theorem cIndex {i j : PTm n} (p d w : PTm n) (eq : Prf PRAAx Γ (i ≐ j)) : Prf PRAAx Γ (C p d w i ≐ C p d w j) := by
  apply congrApp; intro t
  rcases ((by decide : ∀ t : Fin 4, t=0 ∨ t=1 ∨ t=2 ∨ t=3) t) with e|e|e|e <;> subst t <;> first | exact .eqRefl _ | exact eq
theorem decode (s a h j : PTm n) (bound : Prf PRAAx Γ (le j h)) :
    Prf PRAAx Γ (C (base s) h (W (base s) a h) j ≐ D (base s) a (monus h j)) := by
  let p := base s
  refine .orE (lt_or_eq_of_le bound) ?_ ?_
  · have lt : Prf PRAAx (LeanProofs.IPRA.lt j h::Γ) (le (succ j) h) := Prf.hyp0
    let u := monus h (succ j)
    have eq : Prf PRAAx (LeanProofs.IPRA.lt j h::Γ) (h ≐ succ u+j) :=
      (eq_add_of_le lt).eqTrans ((add_comm _ _).eqTrans ((add_succ _ _).eqTrans (succ_add _ _).eqSymm))
    have md := (congrMonus eq (Prf.eqRefl j)).eqTrans (add_monus _ _)
    exact (coefficientBelow _ _ _ _ lt).eqTrans ((digitCg p j (change3 _ p a eq)).eqTrans
      ((diagonal _ _ _ _).eqTrans (change3 _ p a md).eqSymm))
  · have eq : Prf PRAAx ((j ≐ h)::Γ) (j ≐ h) := Prf.hyp0
    have md := (congrMonus (Prf.eqRefl h) eq).eqTrans (monus_self _)
    exact (cIndex p h _ eq).eqTrans ((coefficientLeading _ _ _).eqTrans
      ((change3 _ p a md).eqTrans (dZero p a)).eqSymm)

#print axioms complementCancels
#print axioms shiftDigit
#print axioms wordFits
#print axioms decode
end GRHPort.VariableWord
