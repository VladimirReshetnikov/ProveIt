import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RawExponentTableProgram
import IPRADerivations.Foundations.MixedRadixExpansion

/-! Raw character codes below the original radix horizon are determined
by their live residue digits. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterRawExtensionality

open_ipra
open LeanProofs.IPRA.Foundations.MixedRadix (Pl Cd dP inst2_dP)
open LeanProofs.IPRA.Foundations.MixedRadixExpansion (dgB inst2_dgB reencode)
open RawExponentTableProgram (rawDigit rawBound totientT subst_totientT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def radix : PTm 2 := sndT (var 1)

private def data (q A : PTm n) : PTm n := pairT A (succ (totientT q))

private theorem radix_at (q A r : PTm n) : Γ ⊢[PRAAx] inst2 radix r (data q A) ≐ succ (totientT q) := by
  simpa only [radix,data,inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero] using snd_pair (Γ := Γ) A (succ (totientT q))

private theorem shift_data (q A : PTm n) : Syn.shift (data q A) = data (Syn.shift q) (Syn.shift A) := by
  simp only [Syn.shift,data,subst_pairT,PTm.subst_succ,subst_totientT]

private theorem places_at (q A r : PTm n) : Γ ⊢[PRAAx] Pl radix r (data q A) ≐ pw (succ (totientT q)) r := by
  refine prod_const_of radix r (succ (totientT q)) (data q A) (.allI (.impI ?_))
  rw [shift_data]
  simpa only [Syn.shift,PTm.subst_succ,subst_totientT] using
    radix_at (Γ := lt (var 0) (Syn.shift r) :: Γ.map Fm.shift) (Syn.shift q) (Syn.shift A) (var 0)

private theorem mixed_digit_at (q A r : PTm n) :
    Γ ⊢[PRAAx] inst2 (dgB radix) r (data q A) ≐ rawDigit A (totientT q) r := by
  rw [inst2_dgB]
  exact congrAp2 remF (congrAp2 quoF (fst_pair A (succ (totientT q))) (places_at q A r)) (radix_at q A r)

private theorem decoded_code (q A : PTm n) (hA : Γ ⊢[PRAAx] lt A (rawBound q (totientT q))) :
    Γ ⊢[PRAAx] Cd radix (dgB radix) q (data q A) ≐ A := by
  have positive : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift q) ⟶ lt zero (inst2 radix (var 0) (Syn.shift (data q A)))) := by
    refine .allI (.impI ?_)
    rw [shift_data]
    exact lt_congr (.eqRefl _) (radix_at (Syn.shift q) (Syn.shift A) (var 0)).eqSymm (zero_lt_succ _)
  have h : Γ ⊢[PRAAx] lt (fstT (data q A)) (Pl radix q (data q A)) :=
    lt_congr (fst_pair A (succ (totientT q))).eqSymm (places_at q A q).eqSymm hA
  exact (reencode positive h).eqTrans (fst_pair A (succ (totientT q)))

/-- Equality of all actual radix digits implies equality of the bounded
raw codes at the same original modulus. -/
theorem raw_ext (q A B : PTm n) (hA : Γ ⊢[PRAAx] lt A (rawBound q (totientT q)))
    (hB : Γ ⊢[PRAAx] lt B (rawBound q (totientT q)))
    (hd : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift q) ⟶
      (rawDigit (Syn.shift A) (totientT (Syn.shift q)) (var 0) ≐
        rawDigit (Syn.shift B) (totientT (Syn.shift q)) (var 0)))) :
    Γ ⊢[PRAAx] A ≐ B := by
  have same : Γ ⊢[PRAAx] Cd radix (dgB radix) q (data q A) ≐ Cd radix (dgB radix) q (data q B) := by
    refine sum_congr_bounded (dP radix (dgB radix)) _ _ _ q (.allI (.impI ?_))
    rw [shift_data,shift_data,inst2_dP,inst2_dP]
    let r : PTm (n+1) := var 0
    let q' := Syn.shift q
    let A' := Syn.shift A
    let B' := Syn.shift B
    have d := Prf.impE hd.allOpen.wk (Prf.hyp0 : (lt r q' :: Γ.map Fm.shift) ⊢[PRAAx] lt r q')
    exact congrMul ((mixed_digit_at q' A' r).eqTrans (d.eqTrans (mixed_digit_at q' B' r).eqSymm))
      ((places_at q' A' r).eqTrans (places_at q' B' r).eqSymm)
  exact (decoded_code q A hA).eqSymm.eqTrans (same.eqTrans (decoded_code q B hB))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterRawExtensionality
