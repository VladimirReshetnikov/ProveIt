import FactorWitness
namespace GRHPort.BoolElim
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)
open GRHPort.Scan GRHPort.Division GRHPort.RadixWitness GRHPort.RootOfUnity
open scoped Fm
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
variable {n k : Nat} {Γ : List (Fm PTm n)} {ctx : List String} {x : Env ctx.length n}
private abbrev one : PTm n := num 1
abbrev anyP (f : PR (k+1)) : PR (k+1) := .prec zeroR (.comp clipR (fun _ => binary addR (.proj 1) (atStep f)))
abbrev at' (f : PR (k+1)) (i : PTm n) (u : Env k n) := app f (push i u)
private theorem anyNext (f : PR (k+1)) (i : PTm n) (u : Env k n) : Prf PRAAx Γ
    (at' (anyP f) (succ i) u ≐ app clipR (fun _ => at' (anyP f) i u + at' f i u)) := by
  refine (PRA.precSucc _ _ i u).eqTrans <| (PRA.comp clipR _ _).eqTrans <| congrApp clipR ?_
  intro j
  exact (PRA.comp addR _ _).eqTrans ((addRead _).eqTrans (congrAdd (PRA.proj 1 _) (stepRead _ _ _ _)))

private abbrev clipped (f : PR (k+1)) : PR (k+2) := .comp clipR (fun _ => atStep f)
abbrev allProgram (f : PR (k+1)) : PR (k+1) := .prec (numeral 1) (binary mulR (.proj 1) (clipped f))
abbrev allPre (f : PR (k+1)) (j : PTm n) (x : Env k n) := app (allProgram f) (push j x)
private theorem allZ (f : PR (k+1)) (x : Env k n) : Prf PRAAx Γ (allPre f zero x ≐ one) :=
  (PRA.precZero _ _ _).eqTrans (numRead 1 _)
private theorem allS (f : PR (k+1)) (i : PTm n) (x : Env k n) :
    Prf PRAAx Γ (allPre f (succ i) x ≐ allPre f i x * app clipR (fun _ => app f (push i x))) := by
  refine (PRA.precSucc _ _ i x).eqTrans <| (PRA.comp mulR _ _).eqTrans <| (mulRead _).eqTrans ?_
  exact congrMul (PRA.proj 1 _) ((PRA.comp clipR _ _).eqTrans (congrApp clipR (fun _ => stepRead _ _ _ _)))


theorem clipZero : Prf PRAAx Γ (app clipR (fun _ => (zero : PTm n)) ≐ zero) := by
  have uz : (fun _ : Fin 1 => (zero : PTm n)) = push zero emp := by
    funext i; have hi : i=0 := by omega
    subst i; rfl
  rw [uz]; exact PRA.precZero .zero _ Fin.elim0
private theorem changeIndex (f : PR (k+1)) (u : Env k n) {i j : PTm n} (eq : Prf PRAAx Γ (i ≐ j)) :
    Prf PRAAx Γ (at' f i u ≐ at' f j u) := congrApp _ (fun t => Fin.cases eq (fun _ => .eqRefl _) t)
private theorem subAt {l : Nat} (σ : Env n l) (f : PR (k+1)) (i : PTm n) (u : Env k n) :
    Syn.subst σ (at' f i u) = at' f (Syn.subst σ i) (fun j => Syn.subst σ (u j)) := by
  change app _ _ = app _ _; congr 1; funext j; exact Fin.cases rfl (fun _ => rfl) j
private abbrev tailEnv : Env k (k+2) := fun j => Syn.var j.succ.succ
private abbrev inv (f : PR (k+1)) : Fm PTm (k+2) :=
  le (succ (Syn.var 1)) (Syn.var 0) ⟶ (at' f (Syn.var 1) tailEnv ≐ zero) ⟶ (at' (allProgram f) (Syn.var 0) tailEnv ≐ zero)

/-- A zero row forces a zero universally bounded scan. -/
theorem allZeroWitness (f : PR (k+1)) (j i : PTm n) (u : Env k n)
    (lt : Prf PRAAx Γ (le (succ j) i)) (row : Prf PRAAx Γ (at' f j u ≐ zero)) :
    Prf PRAAx Γ (at' (allProgram f) i u ≐ zero) := by
  have all : Prf PRAAx [] (inv f) := by
    apply LeanProofs.IPRA.ind (inv f) (show (inv f).QF from ⟨trivial,trivial,trivial⟩)
    · simp only [inv,le,Fm.subst_imp,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,subAt,Syn.subst_var,Syn.inst_zero,Syn.inst_one]
      apply Prf.impI
      exact succ_ne_zero' _ ((monus_zero _).eqSymm.eqTrans Prf.hyp0)
    · simp only [inv,le,Fm.subst_imp,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,subAt,Syn.subst_var,Syn.repl_zero,repl_one]
      apply Prf.impI; apply Prf.impI
      let j : PTm (k+2) := Syn.var 1
      let t : PTm (k+2) := Syn.var 0
      let S := le (succ j) (succ t)
      let W := at' f j tailEnv ≐ zero
      let Δ := W :: S :: [inv f]
      have cmp : Prf PRAAx Δ (le j t) := (succ_monus_succ _ _).eqSymm.eqTrans Prf.hyp1
      have hit : Prf PRAAx Δ W := Prf.hyp0
      have ih : Prf PRAAx Δ (inv f) := (show Prf PRAAx [inv f] (inv f) from Prf.hyp0).wk.wk
      apply Prf.eqTrans (allS _ _ _)
      refine .orE (lt_or_eq_of_le cmp) ?_ ?_
      · have prev := Prf.impE (.impE ih.wk (show Prf PRAAx ((LeanProofs.IPRA.lt j t)::Δ) (le (succ j) t) from Prf.hyp0)) hit.wk
        exact (congrMul prev (.eqRefl _)).eqTrans (zero_mul _)
      · have now := (changeIndex f tailEnv (show Prf PRAAx ((j ≐ t)::Δ) (t ≐ j) from Prf.hyp0.eqSymm)).eqTrans hit.wk
        exact (congrMul (.eqRefl _) ((congrApp clipR (fun _ => now)).eqTrans clipZero)).eqTrans (mul_zero _)
  have out := LeanProofs.IPRA.inst (Γ := Γ) all (push i (push j u))
  simp only [inv,le,Fm.subst_imp,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,subAt,Syn.subst_var] at out
  exact .impE (.impE out lt) row


/-- Eliminate an accepted all-scan at an arbitrary object-arithmetic index. -/
theorem allAcceptedRow (f : PR (k+1)) (j L : PTm n) (u : Env k n)
    (bound : Prf PRAAx Γ (le (succ j) L)) (yes : Prf PRAAx Γ (allPre f L u ≐ one)) :
    Prf PRAAx Γ (app clipR (fun _ => at' f j u) ≐ one) := by
  refine .orE (zero_or_succ (at' f j u)) ?_ ?_
  · exact succ_ne_zero' _ (yes.wk.eqSymm.eqTrans (allZeroWitness f j L u bound.wk Prf.hyp0))
  · exact (congrApp clipR (fun _ => Prf.hyp0)).eqTrans (clipS _)
private abbrev bit (a : PTm n) := app clipR (fun _ => a)
private abbrev negBit (a : PTm n) := app isZeroR (fun _ => a)
abbrev lastProgram (f : PR (k+1)) : PR (k+1) :=
  .prec zeroR (binary addR (binary mulR (clipped f) (.proj 0))
    (binary mulR (.comp isZeroR (fun _ => atStep f)) (.proj 1)))
abbrev lastAt (f : PR (k+1)) (i : PTm n) (u : Env k n) := at' (lastProgram f) i u
private theorem lastNext (f : PR (k+1)) (i : PTm n) (u : Env k n) :
    Prf PRAAx Γ (lastAt f (succ i) u ≐
      bit (at' f i u) * i + negBit (at' f i u) * lastAt f i u) := by
  refine (PRA.precSucc _ _ i u).eqTrans <| (PRA.comp addR _ _).eqTrans <| (addRead _).eqTrans ?_
  apply congrAdd
  · refine (PRA.comp mulR _ _).eqTrans <| (mulRead _).eqTrans ?_
    exact congrMul ((PRA.comp clipR _ _).eqTrans (congrApp clipR (fun _ => stepRead _ _ _ _))) (PRA.proj 0 _)
  · refine (PRA.comp mulR _ _).eqTrans <| (mulRead _).eqTrans ?_
    exact congrMul ((PRA.comp isZeroR _ _).eqTrans (congrApp isZeroR (fun _ => stepRead _ _ _ _))) (PRA.proj 1 _)
private theorem lastZ (f : PR (k+1)) (i : PTm n) (u : Env k n) (z : Prf PRAAx Γ (at' f i u ≐ zero)) :
    Prf PRAAx Γ (lastAt f (succ i) u ≐ lastAt f i u) :=
  (lastNext _ _ _).eqTrans <| (congrAdd
    ((congrMul ((congrApp clipR (fun _ => z)).eqTrans clipZero) (.eqRefl _)).eqTrans (zero_mul _))
    ((congrMul ((congrApp isZeroR (fun _ => z)).eqTrans isZ) (.eqRefl _)).eqTrans (one_mul _))).eqTrans (zero_add _)
private theorem lastS (f : PR (k+1)) (i : PTm n) (u : Env k n) (a : PTm n)
    (z : Prf PRAAx Γ (at' f i u ≐ succ a)) : Prf PRAAx Γ (lastAt f (succ i) u ≐ i) :=
  (lastNext _ _ _).eqTrans <| (congrAdd
    ((congrMul ((congrApp clipR (fun _ => z)).eqTrans (clipS _)) (.eqRefl _)).eqTrans (one_mul _))
    ((congrMul ((congrApp isZeroR (fun _ => z)).eqTrans (isS _)) (.eqRefl _)).eqTrans (zero_mul _))).eqTrans (add_zero _)
private abbrev HasRow (f : PR (k+1)) (i : PTm n) (u : Env k n) :=
  le (succ (lastAt f i u)) i ⋏ (bit (at' f (lastAt f i u) u) ≐ one)
private abbrev ChoiceAt (f : PR (k+1)) (i : PTm n) (u : Env k n) :=
  (at' (anyP f) i u ≐ zero) ⋎ HasRow f i u
private abbrev Choice (f : PR (k+1)) : Fm PTm (k+1) := ChoiceAt f count liftEnv
private theorem subBit {l : Nat} (σ : Env n l) (a : PTm n) : Syn.subst σ (bit a) = bit (Syn.subst σ a) := rfl
private theorem anyChoice (f : PR (k+1)) (L : PTm n) (u : Env k n) :
    Prf PRAAx Γ (ChoiceAt f L u) := by
  have all : Prf PRAAx [] (Choice f) := by
    apply LeanProofs.IPRA.ind (Choice f) (show (Choice f).QF from ⟨trivial,trivial,trivial⟩)
    · simp only [Choice,ChoiceAt,HasRow,Fm.subst_or,Fm.subst_and,Fm.subst_eq,le,PTm.subst_monus,PTm.subst_zero,PTm.subst_succ,PTm.subst_num,subBit,lastAt,subAt,count,Syn.subst_var,Syn.inst_zero]
      exact .orI₁ ((PRA.precZero _ _ _).eqTrans (zeroK_eq _))
    · simp only [Choice,ChoiceAt,HasRow,Fm.subst_or,Fm.subst_and,Fm.subst_eq,le,PTm.subst_monus,PTm.subst_zero,PTm.subst_succ,PTm.subst_num,subBit,lastAt,subAt,count,Syn.subst_var,Syn.repl_zero]
      let i : PTm (k+1) := count
      let us : Env k (k+1) := liftEnv
      change Prf PRAAx [Choice f] (ChoiceAt f (succ i) us)
      refine .orE (zero_or_succ (at' f i us)) ?_ ?_
      · let Δ := (at' f i us ≐ zero) :: [Choice f]
        have z : Prf PRAAx Δ (at' f i us ≐ zero) := Prf.hyp0
        have eq := lastZ f i us z
        refine .orE (show Prf PRAAx Δ (ChoiceAt f i us) from Prf.hyp1) ?_ ?_
        · apply Prf.orI₁
          exact (anyNext _ _ _).eqTrans ((congrApp clipR (fun _ => (congrAdd Prf.hyp0 z.wk).eqTrans (zero_add _))).eqTrans clipZero)
        · apply Prf.orI₂
          have old : Prf PRAAx (HasRow f i us :: Δ) (HasRow f i us) := Prf.hyp0
          exact .andI (le_congr (congrSucc eq.wk.eqSymm) (.eqRefl _) (le_trans old.andE₁ (le_succ_self _)))
            ((congrApp clipR (fun _ => changeIndex f us eq.wk)).eqTrans old.andE₂)
      · apply Prf.orI₂
        have z : Prf PRAAx ((at' f i us ≐ succ (pred (at' f i us))) :: [Choice f]) (at' f i us ≐ succ (pred (at' f i us))) := Prf.hyp0
        have eq := lastS f i us _ z
        exact .andI (le_congr (congrSucc eq.eqSymm) (.eqRefl _) (le_refl _))
          ((congrApp clipR (fun _ => (changeIndex f us eq).eqTrans z)).eqTrans (clipS _))
  have out := LeanProofs.IPRA.inst (Γ := Γ) all (push L u)
  simp only [Choice,ChoiceAt,HasRow,Fm.subst_or,Fm.subst_and,Fm.subst_eq,le,PTm.subst_monus,PTm.subst_zero,PTm.subst_succ,PTm.subst_num,subBit,lastAt,subAt,count,Syn.subst_var] at out
  exact out

/-- An accepted existential scan supplies a bounded, successful object PR witness. -/
theorem anyAcceptedRow (f : PR (k+1)) (L : PTm n) (u : Env k n)
    (yes : Prf PRAAx Γ (at' (anyP f) L u ≐ one)) : Prf PRAAx Γ (HasRow f L u) := by
  refine .orE (anyChoice f L u) ?_ Prf.hyp0
  exact succ_ne_zero' _ (yes.wk.eqSymm.eqTrans Prf.hyp0)
private abbrev BoolAt (f : PR (k+1)) (i : PTm n) (u : Env k n) :=
  (at' (allProgram f) i u ≐ zero) ⋎ (at' (allProgram f) i u ≐ one)
private abbrev BoolI (f : PR (k+1)) : Fm PTm (k+1) := BoolAt f count liftEnv
private theorem allBool (f : PR (k+1)) (L : PTm n) (u : Env k n) : Prf PRAAx Γ (BoolAt f L u) := by
  have all : Prf PRAAx [] (BoolI f) := by
    apply LeanProofs.IPRA.ind (BoolI f) (show (BoolI f).QF from ⟨trivial,trivial⟩)
    · simp only [BoolI,BoolAt,Fm.subst_or,Fm.subst_eq,PTm.subst_zero,PTm.subst_num,subAt,count,Syn.subst_var,Syn.inst_zero]
      exact .orI₂ (allZ _ _)
    · simp only [BoolI,BoolAt,Fm.subst_or,Fm.subst_eq,PTm.subst_zero,PTm.subst_num,subAt,count,Syn.subst_var,Syn.repl_zero]
      let i : PTm (k+1) := count
      let us : Env k (k+1) := liftEnv
      change Prf PRAAx [BoolI f] (BoolAt f (succ i) us)
      refine .orE (show Prf PRAAx [BoolI f] (BoolAt f i us) from Prf.hyp0) ?_ ?_
      · exact .orI₁ ((allS _ _ _).eqTrans ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _)))
      · let Δ := (allPre f i us ≐ one) :: [BoolI f]
        have eq : Prf PRAAx Δ (allPre f (succ i) us ≐ bit (at' f i us)) :=
          (allS _ _ _).eqTrans ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (one_mul _))
        refine .orE (zero_or_succ (at' f i us)) ?_ ?_
        · exact .orI₁ (eq.wk.eqTrans ((congrApp clipR (fun _ => Prf.hyp0)).eqTrans clipZero))
        · exact .orI₂ (eq.wk.eqTrans ((congrApp clipR (fun _ => Prf.hyp0)).eqTrans (clipS _)))
  have out := LeanProofs.IPRA.inst (Γ := Γ) all (push L u)
  simp only [BoolI,BoolAt,Fm.subst_or,Fm.subst_eq,PTm.subst_zero,PTm.subst_num,subAt,count,Syn.subst_var] at out
  exact out

/-- The compiled universal aggregate is already Boolean. -/
theorem allIsBit (f : PR (k+1)) (L : PTm n) (u : Env k n)
    (yes : Prf PRAAx Γ (app clipR (fun _ => allPre f L u) ≐ one)) :
    Prf PRAAx Γ (allPre f L u ≐ one) := by
  refine .orE (allBool f L u) ?_ Prf.hyp0
  exact succ_ne_zero' _ (yes.wk.eqSymm.eqTrans ((congrApp clipR (fun _ => Prf.hyp0)).eqTrans clipZero))

#print axioms allAcceptedRow
#print axioms anyAcceptedRow
#print axioms allIsBit
end GRHPort.BoolElim
