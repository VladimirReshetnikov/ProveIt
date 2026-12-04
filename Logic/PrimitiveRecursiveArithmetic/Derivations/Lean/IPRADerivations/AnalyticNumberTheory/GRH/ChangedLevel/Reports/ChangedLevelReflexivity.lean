import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelExponentPacketValidity
import IPRADerivations.Foundations.RuntimePermutationWords

/-!
# Exact reflexivity of the generated change of level

At the original modulus a live retained code has exactly its original
digits. The constant-radix expansion recovers the code, so its rank in
the actual list is the original ordinal.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelReflexivity

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.Foundations
open GeneratedExponentTables (count rawAt rawAt_bound indexOfRaw indexOfRaw_rawAt subst_count subst_rawAt)
open RawCharacterVerifier (nonzeroT)
open RawExponentTableProgram (totientT rawDigit rawBound subst_totientT subst_rawDigit)
open ChangedLevelExponentPacket (changedRaw changedIndex)
open ChangedLevelExponentPacketBounds (changedRaw_bounded)
open ChangedLevelExponentPacketValidity (source_support_at changedRaw_digit_unit changedRaw_digit_nonunit subst_changedRaw)
open RuntimePermutationWords (radixBody places radix_at decoded_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem same_level_digit (q i r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hi : Γ ⊢[PRAAx] lt i (count q))
    (hr : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] rawDigit (changedRaw q q i) (totientT q) r ≐ rawDigit (rawAt q i) (totientT q) r := by
  let a := rawDigit (rawAt q i) (totientT q) r
  let h := totientT q
  let b := eqb (gcd r q) one
  have support : Γ ⊢[PRAAx] nonzeroT a ≐ b := source_support_at q i r hi hr
  have hdiv := dvd_self' hq
  have remEq := (Division.div_mod_of_lt hq hr).andE₂
  have old : Γ ⊢[PRAAx] rawDigit (rawAt q i) h (rem r q) ≐ a := by
    ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl _,.eqRefl _,remEq]
  have scale : Γ ⊢[PRAAx] quo h h ≐ one :=
    Division.quo_eq_mul (Order.phi_pos hq) (Common.mul_one_right h).eqSymm
  refine .orE (zero_or_succ a) ?_ ?_
  · let Δ := (a ≐ zero) :: Γ
    have zeroBit : Δ ⊢[PRAAx] nonzeroT a ≐ zero :=
      (congrMonus (.eqRefl _) (eqb_of_eq Prf.hyp0)).eqTrans (monus_self _)
    exact (changedRaw_digit_nonunit hq.wk hq.wk hdiv.wk hi.wk r hr.wk
      (support.wk.eqSymm.eqTrans zeroBit)).eqTrans Prf.hyp0.eqSymm
  · let Δ := (a ≐ succ (pred a)) :: Γ
    have ha : Δ ⊢[PRAAx] a ≐ succ (pred a) := Prf.hyp0
    have nz : Δ ⊢[PRAAx] neg (a ≐ zero) := .impI (succ_ne_zero (ha.wk.eqSymm.eqTrans Prf.hyp0))
    have oneBit : Δ ⊢[PRAAx] nonzeroT a ≐ one :=
      (congrMonus (.eqRefl _) (eqb_of_ne nz)).eqTrans (monus_zero _)
    have reduced : Δ ⊢[PRAAx] monus a one ≐ pred a :=
      (monus_succ a zero).eqTrans (congrPred (monus_zero a))
    exact (changedRaw_digit_unit hq.wk hq.wk hdiv.wk hi.wk r hr.wk
      (support.wk.eqSymm.eqTrans oneBit)).eqTrans
        ((congrSucc ((congrMul (congrMonus old.wk (.eqRefl _)) scale.wk).eqTrans
          ((Common.mul_one_right _).eqTrans reduced))).eqTrans ha.eqSymm)

/-- At equal levels the full computed raw code is the retained source code. -/
theorem changed_raw_self (q i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hi : Γ ⊢[PRAAx] lt i (count q)) :
    Γ ⊢[PRAAx] changedRaw q q i ≐ rawAt q i := by
  let u := changedRaw q q i
  let v := rawAt q i
  let B := succ (totientT q)
  let decoded := MixedRadixExpansion.dgB radixBody
  have encoded (a : PTm n) (ha : Γ ⊢[PRAAx] lt a (pw B q)) :
      Γ ⊢[PRAAx] MixedRadix.Cd radixBody decoded q (pairT a B) ≐ a := by
    have positive : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
        lt zero (inst2 radixBody (var 0) (Syn.shift (pairT a B)))) := by
      refine .allI (.impI ?_)
      rw [shift_pairT]
      have hB : lt (var 0) (Syn.shift q) :: Γ.map Fm.shift ⊢[PRAAx] lt zero (Syn.shift B) := by
        simpa only [B,Syn.shift,ConciseIPRA.PTm.subst_succ] using
          (zero_lt_succ (Γ := lt (var 0) (Syn.shift q) :: Γ.map Fm.shift) (Syn.shift (totientT q)))
      exact lt_congr (.eqRefl _) (radix_at (Syn.shift B) (Syn.shift a) (var 0)).eqSymm hB
    have fits := lt_congr (fst_pair a B).eqSymm (places B a q).eqSymm ha
    exact (MixedRadixExpansion.reencode positive fits).eqTrans (fst_pair a B)
  have words : Γ ⊢[PRAAx] MixedRadix.Cd radixBody decoded q (pairT u B) ≐
      MixedRadix.Cd radixBody decoded q (pairT v B) := by
    refine sum_congr_bounded _ _ _ _ q (.allI (.impI ?_))
    rw [shift_pairT,shift_pairT,MixedRadix.inst2_dP,MixedRadix.inst2_dP]
    let sh (t : PTm n) := Syn.shift t
    let r : PTm (n+1) := var 0
    let Δ := lt r (sh q) :: Γ.map Fm.shift
    have hqs : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := (Common.pos_shift hq).wk
    have his : Δ ⊢[PRAAx] lt (sh i) (count (sh q)) := by
      simpa only [Δ,sh,Syn.shift,subst_count] using (Order.shift_lt hi).wk (ψ := lt r (sh q))
    have same := same_level_digit (sh q) (sh i) r hqs his Prf.hyp0
    have digit : Δ ⊢[PRAAx] RuntimePermutationWords.digit (sh B) (sh u) r ≐
        RuntimePermutationWords.digit (sh B) (sh v) r := by
      simpa only [u,v,B,sh,rawDigit,RuntimePermutationWords.digit,Syn.shift,
        subst_changedRaw,subst_rawAt,ConciseIPRA.PTm.subst_succ,subst_totientT] using same
    exact congrMul ((decoded_digit (sh B) (sh u) r).eqTrans
      (digit.eqTrans (decoded_digit (sh B) (sh v) r).eqSymm))
      ((places (sh B) (sh u) r).eqTrans (places (sh B) (sh v) r).eqSymm)
  exact (encoded u (changedRaw_bounded q q i hq hq (dvd_self' hq) hi)).eqSymm.eqTrans
    (words.eqTrans (encoded v (rawAt_bound q i hi)))

/-- Changing to the original modulus returns the original retained ordinal. -/
theorem changed_index_self (q i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hi : Γ ⊢[PRAAx] lt i (count q)) :
    Γ ⊢[PRAAx] changedIndex q q i ≐ i := by
  have rankEq : Γ ⊢[PRAAx] changedIndex q q i ≐ indexOfRaw q (rawAt q i) := by
    change Γ ⊢[PRAAx] indexOfRaw q (changedRaw q q i) ≐ indexOfRaw q (rawAt q i)
    ipra_congr (indexOfRaw (var 0) (var 1) : PTm 2) with [.eqRefl q,changed_raw_self q i hq hi]
      using [indexOfRaw,FilteredEnumeration.rank,subst_ap2]
  exact rankEq.eqTrans (indexOfRaw_rawAt q i hi)

theorem actual_changed_raw_self_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (((var 0 ≐ succ (pred (var 0))) ⋏ lt (var 1) (count (var 0))) ⟶
      changedRaw (var 0) (var 0) (var 1) ≐ rawAt (var 0) (var 1)) :=
  closeUniv 2 (.impI (changed_raw_self _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂))

theorem actual_changed_index_self_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (((var 0 ≐ succ (pred (var 0))) ⋏ lt (var 1) (count (var 0))) ⟶
      changedIndex (var 0) (var 0) (var 1) ≐ var 1) :=
  closeUniv 2 (.impI (changed_index_self _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelReflexivity
