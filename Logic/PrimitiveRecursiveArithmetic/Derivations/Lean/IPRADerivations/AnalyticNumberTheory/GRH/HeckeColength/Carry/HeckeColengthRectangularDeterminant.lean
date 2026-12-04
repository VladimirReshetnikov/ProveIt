import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthRectangularPrefixStep
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueIdentityDeterminant

/-! The actual rectangular carrying prefix has the product of its scheduled prime powers as determinant. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRectangularDeterminant

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthCarryCoefficientDeterminant (monic_carry_coefficient_mul_det_at)
open HeckeColengthColumnPrefixDeterminant (columnExponentSum subst_columnExponentSum
  column_exponent_sum_zero column_exponent_sum_succ determinantDigit subst_determinantDigit)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord lift_monic_word_lt)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthPivotSelection (carryColumn)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthRectangularPrefix (rectangularCoefficientPrefix subst_rectangularCoefficientPrefix
  rectangular_coefficient_prefix_zero rectangular_coefficient_prefix_succ monic_rectangular_prefix_pivot_live)
open HeckeColengthResidueDeterminant (residue_determinant_coordinate_reduced)
open HeckeColengthResidueIdentityDeterminant (monic_residue_identity_det_at)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 660000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem determinant_digit_congr (P C m l : PTm k) {A B : PTm k} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] determinantDigit P C A m l ≐ determinantDigit P C B m l := by
  ipra_congr (determinantDigit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl P, .eqRefl C, h, .eqRefl m, .eqRefl l]

private theorem combine_power_scale (p q E j x : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (pw p (entry E j) * rem (pw p (columnExponentSum E j)*x) q) q ≐
      rem (pw p (columnExponentSum E (succ j))*x) q := by
  let a := columnExponentSum E j
  let e := entry E j
  have sum := column_exponent_sum_succ (Γ := Γ) E j
  have powers : Γ ⊢[PRAAx] pw p e * pw p a ≐ pw p (columnExponentSum E (succ j)) :=
    (mul_comm _ _).eqTrans ((pw_add p a e).eqSymm.eqTrans (congrAp2 powF sum.eqSymm (.eqRefl p)))
  have pos := Common.pos_of_one_le hq
  exact (rem_mul_congr pos (.eqRefl _) (rem_rem' _ pos)).eqTrans
    (congrAp2 remF ((mul_assoc _ _ _).eqSymm.eqTrans (congrMul powers (.eqRefl x))) (.eqRefl q))

/-- The cumulative coefficient determinant is the empty coefficient
determinant multiplied by the prime power at the sum of source exponents. -/
theorem monic_rectangular_prefix_det_scale_at (p D S A E m r H N l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (hm : Γ ⊢[PRAAx] le one m) (hN : Γ ⊢[PRAAx] le N r) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] determinantDigit P C (rectangularCoefficientPrefix P C A p E m r N) m l ≐
      rem (pw p (columnExponentSum E N) * determinantDigit P C (residueIdentity P m) m l) (modulus P)) := by
  intro q C P hl
  let p' := Syn.shift p
  let D' := Syn.shift D
  let S' := Syn.shift S
  let H' := Syn.shift H
  let A' := Syn.shift A
  let E' := Syn.shift E
  let m' := Syn.shift m
  let r' := Syn.shift r
  let l' := Syn.shift l
  let q' := pw p' (succ H')
  let F' := prescribedMonicWord p' (succ H') D'
  let C' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' C' S'
  let j : PTm (k+1) := var 0
  let I := determinantDigit P' C' (rectangularCoefficientPrefix P' C' A' p' E' m' r' j) m' l' ≐
    rem (pw p' (columnExponentSum E' j) * determinantDigit P' C' (residueIdentity P' m') m' l') (modulus P')
  have hp : Γ ⊢[PRAAx] le two p := (prime_of_test hpc).andE₁
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have qPos := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have baseDet := residue_determinant_coordinate_reduced (modulus P) (productTable P C) (width P) (unitVector P) (residueIdentity P m) m l qPos hl
  have upto : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · let x := determinantDigit P C (residueIdentity P m) m l
      have e := (congrAp2 powF (column_exponent_sum_zero (Γ := Γ) E) (.eqRefl p)).eqTrans (pw_zero p)
      have scale : Γ ⊢[PRAAx] pw p (columnExponentSum E zero) * x ≐ x :=
        (congrMul e (.eqRefl x)).eqTrans (one_mul x)
      have base := (determinant_digit_congr P C m l (rectangular_coefficient_prefix_zero P C A p E m r)).eqTrans
        (baseDet.eqSymm.eqTrans (congrAp2 remF scale.eqSymm (.eqRefl (modulus P))))
      simpa only [I, q', F', C', P', p', D', S', H', A', E', m', r', l', j, Fm.subst_eq,
        subst_determinantDigit, subst_rectangularCoefficientPrefix, subst_residueIdentity, subst_rawPacketFromTensor, subst_monicProductWord,
        subst_prescribedMonicWord, subst_columnExponentSum, pw, rem, subst_ap2, PTm.subst_mul, modulus,
        subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using base
    · refine .impI ?_
      let Δ := lt j (Syn.shift N) :: I :: Γ.map Fm.shift
      have past : Δ ⊢[PRAAx] I := Prf.hyp0.wk
      have jLt : Δ ⊢[PRAAx] lt j r' := lt_of_lt_of_le Prf.hyp0 (Order.shift_le hN).wk.wk
      have hpc' : Δ ⊢[PRAAx] le one (ap1 primeCode p') := by
        simpa only [Δ, p', Syn.shift, subst_ap1] using (Order.shift_one_le hpc).wk.wk
      have found' : Δ ⊢[PRAAx] lt (firstMonicIrreducibleWord p' D') (pw p' D') := by
        simpa only [Δ, p', D', Syn.shift, pw, subst_ap2, subst_firstMonicIrreducibleWord] using (Order.shift_lt found).wk.wk
      have hl' : Δ ⊢[PRAAx] lt l' (width P') := by
        simpa only [Δ, l', p', D', H', S', q', C', P', F', P, C, q, Syn.shift, width,
          subst_fstT, subst_sndT, subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord,
          pw, subst_ap2, ConciseIPRA.PTm.subst_succ] using (Order.shift_lt hl).wk.wk
      have hq' : Δ ⊢[PRAAx] le two q' := le_trans (prime_of_test hpc').andE₁
        (le_base_pw (Order.lt_succ_of_le (zero_le H')))
      have fit := lift_monic_word_lt p' q' D' (firstMonicIrreducibleWord p' D') (le_trans le_one_two hq')
      have live := monic_rectangular_prefix_pivot_live p' D' S' A' E' m' r' H' j hpc'
        (Order.shift_one_le hD).wk.wk found' (Order.shift_one_le hm).wk.wk jLt
      let K := rectangularCoefficientPrefix P' C' A' p' E' m' r' j
      let X := residueMatrixProductRect P' C' K A' m' r'
      let a := pw p' (entry E' j)
      let M := carryColumn P' C' X a m' j
      have nextK : Δ ⊢[PRAAx] rectangularCoefficientPrefix P' C' A' p' E' m' r' (succ j) ≐
          residueMatrixProduct P' C' M K m' := rectangular_coefficient_prefix_succ P' C' A' p' E' m' r' j
      have scale := monic_carry_coefficient_mul_det_at q' D' F' S' (unitVector P') X K a m' j l' hq'
        (Order.shift_one_le hD).wk.wk fit live hl'
      have step : Δ ⊢[PRAAx] determinantDigit P' C' (rectangularCoefficientPrefix P' C' A' p' E' m' r' (succ j)) m' l' ≐
          rem (a * determinantDigit P' C' K m' l') (modulus P') :=
        (determinant_digit_congr P' C' m' l' nextK).eqTrans scale
      have pos := raw_packet_modulus_positive q' D' C' S' (le_trans le_one_two hq')
      have next := step.eqTrans ((congrAp2 remF (congrMul (.eqRefl (pw p' (entry E' j))) past) (.eqRefl (modulus P'))).eqTrans
        (combine_power_scale p' (modulus P') E' j (determinantDigit P' C' (residueIdentity P' m') m' l') pos))
      simpa only [I, q', F', C', P', p', D', S', H', A', E', m', r', l', j, Fm.subst_eq,
        subst_determinantDigit, subst_rectangularCoefficientPrefix, subst_residueIdentity, subst_rawPacketFromTensor, subst_monicProductWord,
        subst_prescribedMonicWord, subst_columnExponentSum, pw, rem, subst_ap2, PTm.subst_mul, modulus,
        subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using next
  simpa only [I, q', F', C', P', p', D', S', H', A', E', m', r', l', j, Fm.subst_eq,
    subst_determinantDigit, subst_rectangularCoefficientPrefix, subst_residueIdentity, subst_rawPacketFromTensor, subst_monicProductWord,
    subst_prescribedMonicWord, subst_columnExponentSum, pw, rem, subst_ap2, PTm.subst_mul, modulus,
    subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using upto

/-- In the original local residue basis, the determinant of the
computed square carrying certificate is the scheduled scalar. -/
theorem monic_rectangular_prefix_det_at (p D S A E m r H N l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (hm : Γ ⊢[PRAAx] le one m) (hN : Γ ⊢[PRAAx] le N r) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] determinantDigit P C (rectangularCoefficientPrefix P C A p E m r N) m l ≐
      rem (pw p (columnExponentSum E N) * entry (unitVector P) l) (modulus P)) := by
  intro q C P hl
  let F := prescribedMonicWord p (succ H) D
  have hq := le_trans (prime_of_test hpc).andE₁ (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have hF := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have base := monic_residue_identity_det_at q D F S m l hq hD hF hl
  exact (monic_rectangular_prefix_det_scale_at p D S A E m r H N l hpc hD found hm hN hl).eqTrans
    (congrAp2 remF (congrMul (.eqRefl (pw p (columnExponentSum E N))) base) (.eqRefl (modulus P)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRectangularDeterminant
