import StockFermat
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.BoundedSums

namespace GRHPort.RadixWords
open_ipra exports
open LeanProofs.IPRA.Common LeanProofs.IPRA.Division
open GRHPort.Scan GRHPort.Division GRHPort.Horner GRHPort.VariableWord GRHPort.StockFermat
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
variable {n : Nat} {Γ : List (Fm PTm n)}

/-- The digit of the arithmetic library, at an arbitrary positive base. -/
def digitAt (w p j : PTm n) := rem (quo w (pw p j)) p
ipra_subst digitAt
def low (w p k : PTm n) := rem w (pw p k)
ipra_subst low
def high (w p k : PTm n) := quo w (pw p k)
ipra_subst high
def join (a b p k : PTm n) := pw p k * b + a
ipra_subst join

/-- The lower and higher blocks of a bounded word have their stated widths. -/
theorem splitWord (s w u v : PTm n) (bounded : Γ ⊢[PRAAx] lt w (pw (succ s) (u+v))) :
    Γ ⊢[PRAAx] ((lt (low w (succ s) u) (pw (succ s) u)) ⋏
    ((lt (high w (succ s) u) (pw (succ s) v)) ⋏
      (w ≐ join (low w (succ s) u) (high w (succ s) u) (succ s) u))) := by
  have pos := pos_pw (Γ := Γ) (succ_pos s) u
  have parts := div_mod_at (x := w) pos
  exact .andI parts.andE₂ (.andI (quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (pw_add _ _ _) bounded)) parts.andE₁)

/-- Joining words within their widths recovers each of the supplied words. -/
theorem joinWord (s a b u v : PTm n) (aSmall : Γ ⊢[PRAAx] lt a (pw (succ s) u))
    (bSmall : Γ ⊢[PRAAx] lt b (pw (succ s) v)) :
    Γ ⊢[PRAAx] ((lt (join a b (succ s) u) (pw (succ s) (u+v))) ⋏
      ((high (join a b (succ s) u) (succ s) u ≐ b) ⋏
      (low (join a b (succ s) u) (succ s) u ≐ a))) := by
  have parts := div_mod_unique_at (pos_pw (Γ := Γ) (succ_pos s) u)
    (x := join a b (succ s) u) (q := b) (r := a) (.eqRefl _) aSmall
  apply Prf.andI _ parts
  exact lt_congr (.eqRefl _) (pw_add _ _ _).eqSymm
    (lt_mul_of_quo_lt (pos_pw (succ_pos s) u) (lt_congr parts.andE₁.eqSymm (.eqRefl _) bSmall))

theorem lowStep (w s j : PTm n) : Γ ⊢[PRAAx] low w (succ s) (succ j) ≐
    low w (succ s) j + digitAt w (succ s) j * pw (succ s) j := by
  have step := (div_mod_mul (Γ := Γ) (x := w) (pos_pw (succ_pos s) j) (Prf.eqRefl (succ s))).andE₂
  exact (congrAp2 remF (.eqRefl _) (pw_succ _ _)).eqTrans <|
    step.eqTrans ((add_comm _ _).eqTrans (congrAdd (.eqRefl _) (mul_comm _ _)))

private abbrev digitBody : PTm 2 :=
  digitAt (fstT (var 1)) (sndT (var 1)) (var 0) * pw (sndT (var 1)) (var 0)
def expansion (w p k : PTm n) := ap2 (sumF digitBody) k (pairT w p)
ipra_subst expansion

theorem expansionStep (w p j : PTm n) : Γ ⊢[PRAAx] expansion w p (succ j) ≐
    expansion w p j + digitAt w p j * pw p j := by
  refine (sum_succ' digitBody j (pairT w p)).eqTrans (congrAdd (.eqRefl _) ?_)
  simp only [inst2,digitBody,PTm.subst_mul,subst_digitAt,subst_sndT,subst_fstT,pw,subst_ap2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
  exact congrMul (congrAp2 remF (congrAp2 quoF (fst_pair _ _) (congrAp2 powF (.eqRefl _) (snd_pair _ _))) (snd_pair _ _))
    (congrAp2 powF (.eqRefl _) (snd_pair _ _))

private abbrev expansionInv : Fm PTm 3 :=
  expansion (var 2) (succ (var 1)) (var 0) ≐ low (var 2) (succ (var 1)) (var 0)

private theorem expansionInvClosed : ([] : List (Fm PTm 3)) ⊢[PRAAx] expansionInv := by
  ipra_ind [subst_expansion, subst_low]
  · let w : PTm 2 := var 1
    let p : PTm 2 := succ (var 0)
    have parts := div_mod_unique_at (Γ := ([] : List (Fm PTm 2))) (x := w) (d := one) (c := zero)
      (q := w) (r := zero) (.eqRefl _) ((add_zero _).eqTrans (one_mul _)).eqSymm (le_refl _)
    exact (sum_zero _ _).eqTrans ((congrAp2 remF (Prf.eqRefl w) (pw_zero p)).eqTrans parts.andE₂).eqSymm
  · let k : PTm 3 := var 0
    let s : PTm 3 := var 1
    let w : PTm 3 := var 2
    exact (expansionStep w (succ s) k).eqTrans ((congrAdd Prf.hyp0 (.eqRefl _)).eqTrans (lowStep w s k).eqSymm)

theorem expansionLow (w s j : PTm n) : Γ ⊢[PRAAx] expansion w (succ s) j ≐ low w (succ s) j := by
  simpa [expansionInv] using inst (Γ := Γ) expansionInvClosed (![j,s,w] : Fin 3 → PTm n)

/-- Every fixed-width canonical word equals the weighted sum of its lower digits. -/
theorem reconstruct (w s j : PTm n) (small : Γ ⊢[PRAAx] lt w (pw (succ s) j)) :
    Γ ⊢[PRAAx] expansion w (succ s) j ≐ w :=
  (expansionLow _ _ _).eqTrans (div_mod_of_lt (pos_pw (succ_pos s) j) small).andE₂

/-- Match the compiled monic coefficient with the library digit. -/
theorem coefficientDigit (s j k w : PTm n) (inside : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] C (succ s) k w j ≐ digitAt w (succ s) j := by
  let p := succ s
  let D := pw p j
  have div := div_mod_at (Γ := Γ) (x := w) (pos_pw (succ_pos s) j)
  have comp := (witness (Γ := Γ) w D (quo w D) (rem w D)
    (div.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))) div.andE₂).andE₁
  have powerArg : Γ ⊢[PRAAx] Q w (power p j) ≐ Q w D := by
    apply congrApp; intro i; fin_cases i
    · exact .eqRefl _
    · exact powersAgree _ _
  exact (coefficientBelow _ _ _ _ inside).eqTrans
    ((cgR (powerArg.eqTrans comp) (.eqRefl _)).eqTrans (remaindersAgree _ s))


/-- Equality of the variable-length list of literal monic coefficients identifies
two canonical lower words. The scanned coefficients have indices strictly below k. -/
theorem wordExt (s k a b : PTm n)
    (aSmall : Γ ⊢[PRAAx] lt a (pw (succ s) k))
    (bSmall : Γ ⊢[PRAAx] lt b (pw (succ s) k))
    (eqs : Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift k) ⟶
      (C (succ (Syn.shift s)) (Syn.shift k) (Syn.shift a) (var 0) ≐
       C (succ (Syn.shift s)) (Syn.shift k) (Syn.shift b) (var 0))) :
    Γ ⊢[PRAAx] a ≐ b := by
  let P : Fm PTm (n+1) := expansion (Syn.shift a) (succ (Syn.shift s)) (var 0) ≐
    expansion (Syn.shift b) (succ (Syn.shift s)) (var 0)
  have out : Γ ⊢[PRAAx] P.subst (Syn.inst k) := by
    apply qfIndUpTo k (P := P) trivial
    · simp only [P,Fm.subst_eq,subst_expansion,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact (sum_zero _ _).eqTrans (sum_zero _ _).eqSymm
    · simp only [P,Fm.subst_eq,subst_expansion,PTm.subst_succ,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      apply Prf.impI
      let i : PTm (n+1) := var 0
      let Δ := lt i (Syn.shift k) :: P :: Γ.map Fm.shift
      have bound : Δ ⊢[PRAAx] lt i (Syn.shift k) := Prf.hyp0
      have row := Prf.impE eqs.wk.wk bound
      have digits := (coefficientDigit (Γ := Δ) (Syn.shift s) i (Syn.shift k) (Syn.shift a) bound).eqSymm.eqTrans
        (row.eqTrans (coefficientDigit _ _ _ _ bound))
      exact (expansionStep _ _ _).eqTrans ((congrAdd Prf.hyp1 (congrMul digits (.eqRefl _))).eqTrans
        (expansionStep _ _ _).eqSymm)
  simp only [P,Fm.subst_eq,subst_expansion,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at out
  exact (reconstruct _ _ _ aSmall).eqSymm.eqTrans (out.eqTrans (reconstruct _ _ _ bSmall))

#print axioms wordExt

#print axioms joinWord
#print axioms splitWord
#print axioms reconstruct
#print axioms coefficientDigit
end GRHPort.RadixWords
