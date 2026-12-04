import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelExponentPacketValidity

/-!
# Composition of the actual generated changed-level ordinals

The unit mask projects to every divisor. On a surviving row the two
totient quotients multiply to the direct quotient. Consequently the
two lifts pack the same raw code and compute the same target ordinal.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelComposition

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.CrtCoprime (remdvd)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_trans')
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open GeneratedExponentTables (block count subst_block indexOfRaw)
open RawExponentTableProgram (totientT)
open ChangedLevelExponentPacket (liftDigit liftRaw changedRaw changedIndex liftRaw_congr_digits)
open ChangedLevelExponentPacketBounds (totient_scale)
open ChangedLevelExponentPacketValidity (changedIndex_live changedIndex_digit subst_changedRaw)
open ChangedLevelUnitProducts (unit_project)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem quotient_tower (q M N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (hqM : Γ ⊢[PRAAx] dvd q M) (hMN : Γ ⊢[PRAAx] dvd M N) :
    Γ ⊢[PRAAx] quo (totientT M) (totientT q)*quo (totientT N) (totientT M) ≐ quo (totientT N) (totientT q) := by
  let a := totientT q
  let b := totientT M
  let c := totientT N
  let u := quo b a
  let v := quo c b
  let w := quo c a
  have hqN := dvd_trans' hq hM hqM hMN
  have e₁ : Γ ⊢[PRAAx] b ≐ a*u := (totient_scale q M hq hM hqM).andE₂
  have e₂ : Γ ⊢[PRAAx] c ≐ b*v := (totient_scale M N hM hN hMN).andE₂
  have e₃ : Γ ⊢[PRAAx] c ≐ a*w := (totient_scale q N hq hN hqN).andE₂
  have e : Γ ⊢[PRAAx] a*(u*v) ≐ a*w :=
    (mul_assoc a u v).eqSymm.eqTrans
      ((congrMul e₁.eqSymm (.eqRefl v)).eqTrans (e₂.eqSymm.eqTrans e₃))
  exact Common.mul_cancel_eq (Order.phi_pos hq) e

private theorem step_digit (q M N ordinal r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (hqM : Γ ⊢[PRAAx] dvd q M) (hMN : Γ ⊢[PRAAx] dvd M N)
    (hi : Γ ⊢[PRAAx] lt ordinal (count q)) :
    let C := sndT (entry (block q) ordinal)
    let D := sndT (entry (block M) (changedIndex q M ordinal))
    Γ ⊢[PRAAx] liftDigit D M N r ≐ liftDigit C q N r := by
  let C := sndT (entry (block q) ordinal)
  let D := sndT (entry (block M) (changedIndex q M ordinal))
  let s := rem r M
  let e := monus (entry C (rem r q)) one
  let u := quo (totientT M) (totientT q)
  let v := quo (totientT N) (totientT M)
  let w := quo (totientT N) (totientT q)
  have es : Γ ⊢[PRAAx] rem s q ≐ rem r q := remdvd hq hM hqM
  have read := changedIndex_digit hq hM hqM hi s (rem_lt' hM r)
  have product := quotient_tower q M N hq hM hN hqM hMN
  refine .orE (eq_or_ne (gcd r N) one) ?_ ?_
  · let Δ := (gcd r N ≐ one) :: Γ
    have unitM : Δ ⊢[PRAAx] gcd s M ≐ one := unit_project hM.wk hMN.wk Prf.hyp0
    have bM := eqb_of_eq unitM
    have bN := eqb_of_eq (Prf.hyp0 : Δ ⊢[PRAAx] gcd r N ≐ one)
    have d : Δ ⊢[PRAAx] entry D s ≐ succ (e*u) :=
      read.wk.eqTrans ((congrMul bM (congrSucc (congrMul
        (congrMonus (entry_congr (.eqRefl C) es.wk) (.eqRefl one)) (.eqRefl u)))).eqTrans (one_mul _))
    have exponent : Δ ⊢[PRAAx] monus (entry D s) one ≐ e*u :=
      (congrMonus d (.eqRefl one)).eqTrans ((succ_monus_succ _ _).eqTrans (monus_zero _))
    have collapse : Δ ⊢[PRAAx] (monus (entry D s) one)*v ≐ e*w :=
      (congrMul exponent (.eqRefl v)).eqTrans ((mul_assoc e u v).eqTrans (congrMul (.eqRefl e) product.wk))
    change Δ ⊢[PRAAx] (eqb (gcd r N) one * succ (monus (entry D s) one * v)) ≐
      (eqb (gcd r N) one * succ (e*w))
    exact (congrMul bN (congrSucc collapse)).eqTrans (congrMul bN (.eqRefl _)).eqSymm
  · have bit := eqb_of_ne (Prf.hyp0 : neg (gcd r N ≐ one) :: Γ ⊢[PRAAx] neg (gcd r N ≐ one))
    exact ((congrMul bit (.eqRefl _)).eqTrans (zero_mul _)).eqTrans
      ((congrMul bit (.eqRefl _)).eqTrans (zero_mul _)).eqSymm

private theorem subst_changedIndex {k : ℕ} (σ : Fin n → PTm k) (q M ordinal : PTm n) :
    Syn.subst σ (changedIndex q M ordinal) =
      changedIndex (Syn.subst σ q) (Syn.subst σ M) (Syn.subst σ ordinal) := by
  simp only [changedIndex,indexOfRaw,LeanProofs.IPRA.Foundations.FilteredEnumeration.rank,subst_ap2,subst_changedRaw]

/-- Direct and successive change of level pack the same actual digit word. -/
theorem changed_raw_trans (q M N ordinal : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (hqM : Γ ⊢[PRAAx] dvd q M) (hMN : Γ ⊢[PRAAx] dvd M N)
    (hi : Γ ⊢[PRAAx] lt ordinal (count q)) :
    Γ ⊢[PRAAx] changedRaw q N ordinal ≐ changedRaw M N (changedIndex q M ordinal) := by
  refine (liftRaw_congr_digits _ _ M q N (.allI (.impI ?_))).eqSymm
  let sh (u : PTm n) := Syn.shift u
  let r : PTm (n+1) := var 0
  let Δ := lt r (sh N) :: Γ.map Fm.shift
  have hqs : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hq.shift.wk
  have hMs : Δ ⊢[PRAAx] sh M ≐ succ (pred (sh M)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hM.shift.wk
  have hNs : Δ ⊢[PRAAx] sh N ≐ succ (pred (sh N)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hN.shift.wk
  have hqMs : Δ ⊢[PRAAx] dvd (sh q) (sh M) := by simpa [Δ,sh,Fm.shift,Syn.shift] using hqM.shift.wk
  have hMNs : Δ ⊢[PRAAx] dvd (sh M) (sh N) := by simpa [Δ,sh,Fm.shift,Syn.shift] using hMN.shift.wk
  have his : Δ ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by simpa [Δ,sh,Fm.shift,Syn.shift] using hi.shift.wk
  simpa only [Δ,sh,r,Syn.shift,subst_sndT,subst_entry,subst_block,subst_changedIndex] using
    step_digit (sh q) (sh M) (sh N) (sh ordinal) r hqs hMs hNs hqMs hMNs his

/-- Two successive computed selectors agree exactly with the direct
selector at the final modulus, including repeated-prime steps. -/
theorem changed_index_trans (q M N ordinal : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (hqM : Γ ⊢[PRAAx] dvd q M) (hMN : Γ ⊢[PRAAx] dvd M N)
    (hi : Γ ⊢[PRAAx] lt ordinal (count q)) :
    Γ ⊢[PRAAx] changedIndex q N ordinal ≐ changedIndex M N (changedIndex q M ordinal) := by
  change Γ ⊢[PRAAx] indexOfRaw N (changedRaw q N ordinal) ≐ indexOfRaw N (changedRaw M N (changedIndex q M ordinal))
  ipra_congr (indexOfRaw (var 0) (var 1) : PTm 2)
    with [.eqRefl N,changed_raw_trans q M N ordinal hq hM hN hqM hMN hi]
    using [indexOfRaw,LeanProofs.IPRA.Foundations.FilteredEnumeration.rank,subst_ap2]

theorem actual_changed_index_trans_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (((var 0 ≐ succ (pred (var 0))) ⋏ (var 1 ≐ succ (pred (var 1))) ⋏ (var 2 ≐ succ (pred (var 2))) ⋏
      dvd (var 0) (var 1) ⋏ dvd (var 1) (var 2) ⋏ lt (var 3) (count (var 0))) ⟶
      changedIndex (var 0) (var 2) (var 3) ≐ changedIndex (var 1) (var 2) (changedIndex (var 0) (var 1) (var 3))) :=
  closeUniv 4 (.impI (changed_index_trans _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelComposition
