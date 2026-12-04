import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelExponentPacket
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiDivides

/-!
# Object bounds for changing the level of a generated character packet

The source packet is a radix table. Divisibility of the levels gives
divisibility of the actual totients, so every lifted digit fits in the
target radix. This discharges the width premise of the packet lookup.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelExponentPacketBounds

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd' dvd_le')
open GeneratedExponentTables (block count rawAt retention block_entry subst_block subst_count)
open RawExponentTableProgram (totientT rawDigit rawBound rawTable rawTable_entry subst_totientT)
open ChangedLevelExponentPacket (liftDigit liftDigitsBounded changedRaw changedIndex
  liftRaw_bounded changedIndex_lookup changedIndex_digit)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The radix entry read from an actual live source packet is below φ(q)+1. -/
theorem sourceDigit_lt (q i r : PTm n) (hi : Γ ⊢[PRAAx] lt i (count q))
    (hr : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] lt (entry (sndT (entry (block q) i)) r) (succ (totientT q)) := by
  let h := totientT q
  let a := rawAt q i
  have hc : Γ ⊢[PRAAx] sndT (entry (block q) i) ≐ rawTable a q h :=
    (congrSnd (block_entry q i hi)).eqTrans (snd_pair _ _)
  have he := (entry_congr hc (.eqRefl r)).eqTrans (rawTable_entry a q h r hr)
  have hd : Γ ⊢[PRAAx] lt (rawDigit a h r) (succ h) := rem_lt' (Common.succ_pos h) _
  exact lt_congr he.eqSymm (.eqRefl _) hd

/-- The quotient of the actual totients is positive and scales the source order exactly. -/
theorem totient_scale (q Q : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hdiv : Γ ⊢[PRAAx] dvd q Q) :
    Γ ⊢[PRAAx] le one (quo (totientT Q) (totientT q)) ⋏
      totientT Q ≐ totientT q * quo (totientT Q) (totientT q) := by
  let h := totientT q
  let H := totientT Q
  have hh : Γ ⊢[PRAAx] h ≐ succ (pred h) := Order.phi_pos hq
  have hH : Γ ⊢[PRAAx] H ≐ succ (pred H) := Order.phi_pos hQ
  have hd : Γ ⊢[PRAAx] dvd h H := PhiDivides.phi_divides_at hq hdiv
  refine .andI (Division.le_quo_of_mul_le hh ?_) (eq_of_dvd' hh hd)
  exact le_congr (Common.mul_one_right h).eqSymm (.eqRefl _) (dvd_le' hh hd hH)

/-- Every digit of the actual lifted source program fits in the target radix. -/
theorem changedDigit_lt (q Q i r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hdiv : Γ ⊢[PRAAx] dvd q Q) (hi : Γ ⊢[PRAAx] lt i (count q)) :
    Γ ⊢[PRAAx] lt (liftDigit (sndT (entry (block q) i)) q Q r) (succ (totientT Q)) := by
  let h := totientT q
  let H := totientT Q
  let a := entry (sndT (entry (block q) i)) (rem r q)
  let b := eqb (gcd r Q) one
  let v := quo H h
  have hh : Γ ⊢[PRAAx] h ≐ succ (pred h) := Order.phi_pos hq
  have hr := sourceDigit_lt q i (rem r q) hi (rem_lt' hq r)
  have hle := le_congr (.eqRefl a) ((hh.eqTrans (succ_eq_add_one _)).eqTrans (add_comm _ _))
    (Order.le_of_lt_succ hr)
  have hlow := Order.monus_le_of_le_add hle
  have hs := totient_scale q Q hq hQ hdiv
  have hm : Γ ⊢[PRAAx] lt (monus a one * v) (h * v) :=
    Order.mul_lt_mul_right hs.andE₁ (lt_congr (.eqRefl _) hh.eqSymm (Order.lt_succ_of_le hlow))
  have hb : Γ ⊢[PRAAx] le (b * succ (monus a one * v)) (succ (monus a one * v)) :=
    le_congr (.eqRefl _) (one_mul _) (mul_le_mul_right _ (Common.eqb_le_one _ _))
  exact Order.lt_succ_of_le (le_trans hb (le_congr (.eqRefl _) hs.andE₂.eqSymm hm))

/-- Bounded range of all the actual lifted digits, as an object formula. -/
theorem changedDigits_bounded (q Q i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hdiv : Γ ⊢[PRAAx] dvd q Q) (hi : Γ ⊢[PRAAx] lt i (count q)) :
    Γ ⊢[PRAAx] liftDigitsBounded (sndT (entry (block q) i)) q Q := by
  refine .allI (.impI ?_)
  let L := lt (var 0) (Syn.shift Q)
  have hq' := (Common.pos_shift hq).wk (ψ := L)
  have hQ' := (Common.pos_shift hQ).wk (ψ := L)
  have hd' := (Gcd.shift_dvd hdiv).wk (ψ := L)
  have hi' : L :: Γ.map Fm.shift ⊢[PRAAx] lt (Syn.shift i) (count (Syn.shift q)) := by
    simpa only [Syn.shift,subst_count] using (Order.shift_lt hi).wk (ψ := L)
  simpa only [L,Syn.shift,subst_sndT,subst_entry,subst_block,ConciseIPRA.PTm.subst_succ,subst_totientT] using
    changedDigit_lt (Syn.shift q) (Syn.shift Q) (Syn.shift i) (var 0) hq' hQ' hd' hi'

/-- A live source packet at positive divisible levels yields a bounded raw lift. -/
theorem changedRaw_bounded (q Q i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hdiv : Γ ⊢[PRAAx] dvd q Q) (hi : Γ ⊢[PRAAx] lt i (count q)) :
    Γ ⊢[PRAAx] lt (changedRaw q Q i) (rawBound Q (totientT Q)) :=
  liftRaw_bounded _ q Q (changedDigits_bounded q Q i hq hQ hdiv hi)

/-- The actual index lookup requires only a live source and a successful target retention test
at positive divisible levels. -/
theorem changedIndex_lookup_of_dvd (q Q i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hdiv : Γ ⊢[PRAAx] dvd q Q) (hi : Γ ⊢[PRAAx] lt i (count q))
    (hk : Γ ⊢[PRAAx] neg (retention Q (changedRaw q Q i) ≐ zero)) :
    Γ ⊢[PRAAx] lt (changedIndex q Q i) (count Q) ⋏
      entry (block Q) (changedIndex q Q i) ≐ pairT (totientT Q) (rawTable (changedRaw q Q i) Q (totientT Q)) :=
  changedIndex_lookup q Q i (changedDigits_bounded q Q i hq hQ hdiv hi) hk

/-- At each live residue of the selected table, read the lifted source digit. -/
theorem changedIndex_digit_of_dvd (q Q i r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hdiv : Γ ⊢[PRAAx] dvd q Q) (hi : Γ ⊢[PRAAx] lt i (count q))
    (hk : Γ ⊢[PRAAx] neg (retention Q (changedRaw q Q i) ≐ zero)) (hr : Γ ⊢[PRAAx] lt r Q) :
    Γ ⊢[PRAAx] entry (sndT (entry (block Q) (changedIndex q Q i))) r ≐
      liftDigit (sndT (entry (block q) i)) q Q r :=
  changedIndex_digit q Q i r (changedDigits_bounded q Q i hq hQ hdiv hi) hk hr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelExponentPacketBounds
