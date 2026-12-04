import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthResidueMinorSign
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthResidueRowMovement

/-!
# The determinant sign of the actual bounded row movement

Each live exchange negates the same reduced residue coordinate.
The whole movement gives its parity factor at any positive modulus.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueRowSign

open_ipra exports
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (add_lt_left)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant residue_determinant_coordinate_reduced)
open HeckeColengthResidueMinorSign (residueSignBit subst_residueSignBit residue_sign_add_bits)
open HeckeColengthResidueRowPair (exchangeResidueRows residue_determinant_exchange_sum_zero)
open HeckeColengthResidueRowMovement (moveResidueRow subst_moveResidueRow move_residue_row_zero move_residue_row_succ)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)

set_option autoImplicit false
set_option maxHeartbeats 460000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def detAt (q T D U A m l : PTm k) : PTm k :=
  entry (residueDeterminant q T D U A m) l

ipra_subst detAt [subst_entry, subst_residueDeterminant]

private theorem det_congr (q T D U m l : PTm k) {A B : PTm k}
    (h : Γ ⊢[PRAAx] A ≐ B) : Γ ⊢[PRAAx] detAt q T D U A m l ≐ detAt q T D U B m l := by
  ipra_congr (detAt (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [.eqRefl q, .eqRefl T, .eqRefl D, .eqRefl U, h, .eqRefl m, .eqRefl l]

/-- A single adjacent row exchange multiplies the original
determinant coordinate by the residue of minus one. -/
theorem residue_determinant_exchange_sign (q T D U A m j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D) (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    let a := entry (residueDeterminant q T D U A m) l
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U (exchangeResidueRows A m j) m) l ≐ rem (monus q one * a) q := by
  intro a
  let B := exchangeResidueRows A m j
  let b := detAt q T D U B m l
  let c := monus q one
  have hp := Common.pos_of_one_le hq
  have eq : Γ ⊢[PRAAx] c*a+a ≐ q*a :=
    (congrAdd (.eqRefl _) (one_mul a).eqSymm).eqTrans ((add_mul _ _ _).eqSymm.eqTrans
      (congrMul ((add_comm _ _).eqTrans (eq_add_of_le hq).eqSymm) (.eqRefl a)))
  have mulZero : Γ ⊢[PRAAx] rem (q*a) q ≐ zero :=
    (congrAp2 remF (zero_add _).eqSymm (.eqRefl q)).eqTrans ((rem_add_mul' hp).eqTrans (rem_zero q))
  have paired : Γ ⊢[PRAAx] rem (b+a) q ≐ zero := residue_determinant_exchange_sum_zero q T D U A m j l hq hl hj
  have opposite := rem_of_balanced_add hp (.eqRefl (b+a)) eq (.eqRefl (rem a q)) (paired.eqTrans mulZero.eqSymm)
  exact (residue_determinant_coordinate_reduced q T D U B m l hq hl).eqSymm.eqTrans opposite

private theorem combine_sign (q n a : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (monus q one * rem (residueSignBit q (par n) * a) q) q ≐
      rem (residueSignBit q (par (succ n)) * a) q := by
  let hp := Common.pos_of_one_le hq
  let s := residueSignBit q (par n)
  have weight : Γ ⊢[PRAAx] residueSignBit q one ≐ monus q one := sel_one (.eqRefl one)
  have parOne : Γ ⊢[PRAAx] par (one : PTm k) ≐ one :=
    (par_succ zero).eqTrans ((congrMonus (.eqRefl one) par_zero).eqTrans (monus_zero one))
  have parity : Γ ⊢[PRAAx] par (succ n) ≐ par (par n + one) :=
    ((congrAp1 parF (succ_eq_add_one n)).eqTrans (par_add n one)).eqTrans
      (congrAp1 parF (congrAdd (.eqRefl (par n)) parOne))
  have eq : Γ ⊢[PRAAx] residueSignBit q (par (succ n)) ≐ residueSignBit q (par (par n + one)) := by
    ipra_congr (residueSignBit (var 0) (var 1) : PTm 2) with [.eqRefl q, parity]
  have signProduct := (congrAp2 remF eq (.eqRefl q)).eqTrans
    ((residue_sign_add_bits q (par n) one hq (par_cases n) (.orI₂ (.eqRefl one))).eqTrans
      (congrAp2 remF ((congrMul (.eqRefl s) weight).eqTrans (mul_comm _ _)) (.eqRefl q)))
  exact (rem_mul_congr hp (.eqRefl (rem (monus q one) q)) (rem_rem' _ hp)).eqTrans
    ((congrAp2 remF (mul_assoc _ _ _).eqSymm (.eqRefl q)).eqTrans
      (rem_mul_congr hp signProduct.eqSymm (.eqRefl (rem a q))))

/-- The actual bounded row movement multiplies the literal
determinant coordinate by the sign of its number of exchanges. -/
theorem move_residue_row_determinant_sign (q T D U A m i N l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D) (hn : Γ ⊢[PRAAx] lt (i+N) m) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U (moveResidueRow A m i N) m) l ≐
      rem (residueSignBit q (par N) * entry (residueDeterminant q T D U A m) l) q := by
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let U' := Syn.shift U
  let A' := Syn.shift A
  let m' := Syn.shift m
  let i' := Syn.shift i
  let N' := Syn.shift N
  let l' := Syn.shift l
  let t : PTm (k+1) := var 0
  let I : Fm PTm (k+1) := detAt q' T' D' U' (moveResidueRow A' m' i' t) m' l' ≐
    rem (residueSignBit q' (par t) * detAt q' T' D' U' A' m' l') q'
  have atN : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · have zeroSign : Γ ⊢[PRAAx] residueSignBit q (par zero) ≐ one := sel_zero par_zero
      have initial := det_congr q T D U m l (move_residue_row_zero (Γ := Γ) A m i)
      have unchanged := (congrAp2 remF ((congrMul zeroSign (.eqRefl (detAt q T D U A m l))).eqTrans
        (one_mul _)) (.eqRefl q)).eqTrans (residue_determinant_coordinate_reduced q T D U A m l hq hl)
      simpa only [I, q', T', D', U', A', m', i', l', t, Fm.subst_eq, subst_detAt, subst_moveResidueRow,
        subst_residueSignBit, rem, par, subst_ap2, subst_ap1, PTm.subst_mul, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] using initial.eqTrans unchanged.eqSymm
    · refine .impI ?_
      let Δ := lt t N' :: I :: Γ.map Fm.shift
      let B := moveResidueRow A' m' i' t
      have pos : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le hq).wk.wk
      have live : Δ ⊢[PRAAx] lt l' D' := (Order.shift_lt hl).wk.wk
      have bound : Δ ⊢[PRAAx] lt (i'+N') m' := by
        simpa only [Δ, i', N', m', Syn.shift, PTm.subst_add] using (Order.shift_lt hn).wk.wk
      have active := lt_of_le_of_lt (add_lt_left i' (Prf.hyp0 : Δ ⊢[PRAAx] lt t N')) bound
      have skip := det_congr q' T' D' U' m' l' (move_residue_row_succ (Γ := Δ) A' m' i' t)
      have swapped := residue_determinant_exchange_sign q' T' D' U' B m' (i'+t) l' pos live active
      have old : Δ ⊢[PRAAx] I := Prf.hyp0.wk
      have substOld := congrAp2 remF (congrMul (.eqRefl (monus q' one)) old) (.eqRefl q')
      have finish := skip.eqTrans (swapped.eqTrans (substOld.eqTrans (combine_sign q' t (detAt q' T' D' U' A' m' l') pos)))
      simpa only [I, Δ, q', T', D', U', A', m', i', N', l', t, Fm.subst_eq, subst_detAt, subst_moveResidueRow,
        subst_residueSignBit, rem, par, subst_ap2, subst_ap1, PTm.subst_mul, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift] using finish
  have result : Γ ⊢[PRAAx] detAt q T D U (moveResidueRow A m i N) m l ≐
      rem (residueSignBit q (par N) * detAt q T D U A m l) q := by
    simpa only [I, q', T', D', U', A', m', i', l', t, Fm.subst_eq, subst_detAt, subst_moveResidueRow,
      subst_residueSignBit, rem, par, subst_ap2, subst_ap1, PTm.subst_mul, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using atN
  exact result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueRowSign
