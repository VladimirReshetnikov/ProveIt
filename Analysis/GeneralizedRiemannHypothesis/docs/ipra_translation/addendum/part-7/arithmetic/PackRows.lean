import RadixWords

namespace GRHPort.PackRows
open_ipra exports
open LeanProofs.IPRA.Common LeanProofs.IPRA.Division
open GRHPort.RadixWords GRHPort.Horner
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false
variable {n : Nat} {Γ : List (Fm PTm n)}

def datum (f : PTm 2) (j x p : PTm n) := rem (inst2 f j x) p
ipra_subst datum
private abbrev body (f : PTm 2) : PTm 2 :=
  datum f (var 0) (fstT (var 1)) (sndT (var 1)) * pw (sndT (var 1)) (var 0)
def pack (f : PTm 2) (k x p : PTm n) := ap2 (sumF (body f)) k (pairT x p)
ipra_subst pack

theorem packStep (f : PTm 2) (k x p : PTm n) :
    Γ ⊢[PRAAx] pack f (succ k) x p ≐ pack f k x p + datum f k x p * pw p k := by
  refine (sum_succ' (body f) k (pairT x p)).eqTrans (congrAdd (.eqRefl _) ?_)
  simp only [inst2,body,PTm.subst_mul,subst_datum,subst_sndT,subst_fstT,pw,subst_ap2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
  exact congrMul (congrAp2 remF (congrInst2 f (.eqRefl _) (fst_pair _ _)) (snd_pair _ _))
    (congrAp2 powF (.eqRefl _) (snd_pair _ _))

private abbrev smallF (f : PTm 2) : Fm PTm 3 :=
  lt (pack f (var 0) (var 1) (succ (var 2))) (pw (succ (var 2)) (var 0))
private theorem small0 (f : PTm 2) : ([] : List (Fm PTm 3)) ⊢[PRAAx] smallF f := by
  ipra_ind [smallF, lt, le, subst_pack, pw, subst_ap2]
  · exact lt_congr (sum_zero _ _).eqSymm (pw_zero _).eqSymm (le_refl _)
  · let k : PTm 3 := var 0
    let x : PTm 3 := var 1
    let s : PTm 3 := var 2
    let p := succ s
    let a := pack f k x p
    let b := datum f k x p
    have sm : [smallF f] ⊢[PRAAx] lt a (pw p k) := Prf.hyp0
    have bs : [smallF f] ⊢[PRAAx] lt b (pw p one) :=
      lt_congr (.eqRefl _) (LeanProofs.IPRA.pw_one _).eqSymm (div_mod _ s).andE₂
    have e := (joinWord s a b k one sm bs).andE₁
    have rep : [smallF f] ⊢[PRAAx] join a b p k ≐ pack f (succ k) x p := by
      refine Prf.eqTrans ?_ (packStep f k x p).eqSymm
      exact (LeanProofs.IPRA.add_comm _ _).eqTrans (congrAdd (.eqRefl _) (LeanProofs.IPRA.mul_comm _ _))
    exact lt_congr rep (congrAp2 powF (succ_eq_add_one _).eqSymm (.eqRefl _)) e

theorem wordBound (f : PTm 2) (k x s : PTm n) : Γ ⊢[PRAAx] lt (pack f k x (succ s)) (pw (succ s) k) := by
  simpa [smallF] using inst (Γ := Γ) (small0 f) (![k,x,s] : Fin 3 → PTm n)

private theorem preserve (w s i k b : PTm n) (ltik : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] digitAt (w+b*pw (succ s) k) (succ s) i ≐ digitAt w (succ s) i := by
  let p := succ s
  let P := pw p i
  let t := monus k (succ i)
  let z := pw p t
  let u := b*z
  have ee := eq_add_of_le ltik
  have decomp : Γ ⊢[PRAAx] pw p k ≐ P*p*z :=
    (congrAp2 powF ee (.eqRefl _)).eqTrans ((pw_add _ _ _).eqTrans (congrMul (pw_succ _ _) (.eqRefl _)))
  have shape : Γ ⊢[PRAAx] w+b*pw p k ≐ w+P*(p*u) := by
    apply congrAdd (.eqRefl _)
    refine (congrMul (.eqRefl _) decomp).eqTrans ?_
    change Γ ⊢[PRAAx] b*(P*p*z) ≐ P*(p*(b*z))
    apply deriveNat; ipra_simps; ring
  have qt := Prf.andE₁ (div_mod_add_mul (Γ := Γ) (x := w) (k := p*u) (pos_pw (succ_pos s) i))
  exact (congrAp2 remF ((congrAp2 quoF shape (.eqRefl _)).eqTrans qt) (.eqRefl _)).eqTrans
    (div_mod_add_mul (x := quo w P) (k := u) (Prf.eqRefl p)).andE₂

private theorem top (f : PTm 2) (k x s : PTm n) :
    Γ ⊢[PRAAx] digitAt (pack f (succ k) x (succ s)) (succ s) k ≐ datum f k x (succ s) := by
  let p := succ s
  let a := pack f k x p
  let b := datum f k x p
  have bound := (div_mod (Γ := Γ) (inst2 f k x) s).andE₂
  have e := joinWord s a b k one (wordBound f k x s) (lt_congr (.eqRefl _) (LeanProofs.IPRA.pw_one _).eqSymm bound)
  have rep : Γ ⊢[PRAAx] pack f (succ k) x p ≐ join a b p k :=
    (packStep f k x p).eqTrans ((LeanProofs.IPRA.add_comm _ _).eqTrans (congrAdd (LeanProofs.IPRA.mul_comm _ _) (.eqRefl _)))
  exact (congrAp2 remF ((congrAp2 quoF rep (.eqRefl _)).eqTrans e.andE₂.andE₁) (.eqRefl _)).eqTrans
    (div_mod_of_lt (Prf.eqRefl p) bound).andE₂

private abbrev readF (f : PTm 2) : Fm PTm 4 :=
  let k := var 0
  let i := var 1
  let x := var 2
  let p := succ (var 3)
  lt i k ⟶ (digitAt (pack f k x p) p i ≐ datum f i x p)
private theorem read0 (f : PTm 2) : ([] : List (Fm PTm 4)) ⊢[PRAAx] readF f := by
  ipra_ind (⟨trivial,trivial⟩) [readF,lt,le,subst_pack,subst_digitAt,subst_datum]
  · apply Prf.impI
    exact succ_ne_zero' _ ((monus_zero _).eqSymm.eqTrans Prf.hyp0)
  · let k : PTm 4 := var 0
    let i : PTm 4 := var 1
    let x : PTm 4 := var 2
    let s : PTm 4 := var 3
    let p := succ s
    apply Prf.impI
    let Δ := lt i (succ k) :: [readF f]
    have ik : Δ ⊢[PRAAx] le i k := (succ_monus_succ _ _).eqSymm.eqTrans Prf.hyp0
    refine .orE (lt_or_eq_of_le ik) ?_ ?_
    · let Δ' := lt i k :: Δ
      have hlt : Δ' ⊢[PRAAx] lt i k := Prf.hyp0
      have prev := Prf.impE (show Δ' ⊢[PRAAx] readF f from (show [readF f] ⊢[PRAAx] readF f from Prf.hyp0).wk.wk) hlt
      exact (congrAp2 remF (congrAp2 quoF (packStep f k x p) (.eqRefl _)) (.eqRefl _)).eqTrans
        ((preserve _ s i k _ hlt).eqTrans prev)
    · let Δ' := (i ≐ k) :: Δ
      have eq : Δ' ⊢[PRAAx] i ≐ k := Prf.hyp0
      exact (congrAp2 remF (congrAp2 quoF (.eqRefl _) (congrAp2 powF eq (.eqRefl _))) (.eqRefl _)).eqTrans
        ((top f k x s).eqTrans (congrAp2 remF (congrInst2 f eq.eqSymm (.eqRefl _)) (.eqRefl _)))

/-- Every primitive-recursive coefficient row yields a canonical monic lower word,
whose literal digit at each valid object index is its prescribed residue. -/
theorem readCoefficient (f : PTm 2) (k i x s : PTm n) (guard : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] C (succ s) k (pack f k x (succ s)) i ≐ datum f i x (succ s) := by
  have all := inst (Γ := Γ) (read0 f) (![k,i,x,s] : Fin 4 → PTm n)
  simp [readF] at all
  exact (coefficientDigit _ _ _ _ guard).eqTrans (Prf.impE all guard)

#print axioms wordBound
#print axioms readCoefficient
end GRHPort.PackRows
