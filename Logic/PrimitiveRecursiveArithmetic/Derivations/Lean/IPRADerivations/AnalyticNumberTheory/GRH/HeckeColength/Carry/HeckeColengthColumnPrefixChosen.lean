import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthColumnPrefixStep

/-! The computed successor satisfies its whole prescribed column restriction. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnPrefixChosen

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryScale (scaled_carry_coordinate_reduced)
open HeckeColengthColumnPrefix (carryColumnPrefix subst_carryColumnPrefix carry_column_prefix_succ)
open HeckeColengthColumnPrefixLive (monic_prescribed_column_prefix_live)
open HeckeColengthColumnPrefixStep (monic_prescribed_column_prefix_step_at)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord)
open HeckeColengthNormalizedColumn (divisibleSourceColumn subst_divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn source_column_at)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The newly carried column is reduced and divisible at every live row
and residue coordinate. -/
theorem monic_prescribed_column_prefix_chosen (p D S A E m H N : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (hN : Γ ⊢[PRAAx] lt N m)
    (he : Γ ⊢[PRAAx] le (entry E N) (succ H)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let B := carryColumnPrefix P C A p E m (succ N)
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one (sourceColumn A m zero) m) →
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) (pw p (entry E N)) (sourceColumn B m N) m) := by
  intro q C P B first
  refine .allI (.impI (.allI (.impI ?_)))
  let p' := Syn.shift (Syn.shift p)
  let D' := Syn.shift (Syn.shift D)
  let S' := Syn.shift (Syn.shift S)
  let A' := Syn.shift (Syn.shift A)
  let E' := Syn.shift (Syn.shift E)
  let m' := Syn.shift (Syn.shift m)
  let H' := Syn.shift (Syn.shift H)
  let N' := Syn.shift (Syn.shift N)
  let q' := pw p' (succ H')
  let C' := monicProductWord q' D' (prescribedMonicWord p' (succ H') D')
  let P' := rawPacketFromTensor q' D' C' S'
  let prev := carryColumnPrefix P' C' A' p' E' m' N'
  let B' := carryColumnPrefix P' C' A' p' E' m' (succ N')
  let e := pw p' (entry E' N')
  let i : PTm (k+2) := var 1
  let l : PTm (k+2) := var 0
  let Δ := lt l (Syn.shift (Syn.shift (width P))) :: (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i m' := by
    have raw : Δ ⊢[PRAAx] (lt (var 0) (Syn.shift m)).shift := Prf.hyp0.wk
    simpa only [i, m', Fm.shift, Syn.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one] using raw
  have hl : Δ ⊢[PRAAx] lt l (width P') := by
    simpa only [Δ, l, P', C', q', p', H', D', S', P, C, q, Syn.shift, width, subst_fstT, subst_sndT,
      subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2,
      ConciseIPRA.PTm.subst_succ] using (Prf.hyp0 : Δ ⊢[PRAAx] lt l (Syn.shift (Syn.shift (width P))))
  have hpc' : Δ ⊢[PRAAx] le one (ap1 primeCode p') := by
    simpa only [Δ, p', Syn.shift, subst_ap1, List.map_cons] using (Order.shift_one_le (Order.shift_one_le hpc)).wk.wk
  have hD' : Δ ⊢[PRAAx] le one D' := (Order.shift_one_le (Order.shift_one_le hD)).wk.wk
  have found' : Δ ⊢[PRAAx] lt (firstMonicIrreducibleWord p' D') (pw p' D') := by
    simpa only [Δ, p', D', Syn.shift, pw, subst_ap2, subst_firstMonicIrreducibleWord, List.map_cons] using
      (Order.shift_lt (Order.shift_lt found)).wk.wk
  have hN' : Δ ⊢[PRAAx] lt N' m' := (Order.shift_lt (Order.shift_lt hN)).wk.wk
  have he' : Δ ⊢[PRAAx] le (entry E' N') (succ H') := by
    simpa only [Δ, E', N', H', Syn.shift, subst_entry, ConciseIPRA.PTm.subst_succ, List.map_cons] using
      (Order.shift_le (Order.shift_le he)).wk.wk
  have first' : Δ ⊢[PRAAx] divisibleSourceColumn (modulus P') (width P') one (sourceColumn A' m' zero) m' := by
    simpa only [Δ, p', D', H', S', A', m', q', C', P', P, C, q, Fm.shift, Syn.shift, List.map_cons,
      subst_divisibleSourceColumn, subst_sourceColumn, subst_rawPacketFromTensor, subst_monicProductWord,
      subst_prescribedMonicWord, width, modulus, subst_fstT, subst_sndT, pw, subst_ap2, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using first.shift.shift.wk.wk
  have divisible := (monic_prescribed_column_prefix_step_at p' D' S' A' E' m' H' N' i l hpc' hD' found' hN' hi he' first' hl).andE₂
  have r := monic_prescribed_column_prefix_live p' D' S' A' E' m' H' N' hpc' hD' found' hN' first'
  have pos := raw_packet_modulus_positive q' D' C' S' (pw_one_le (le_trans le_one_two (prime_of_test hpc').andE₁) (succ H'))
  have scale := scaled_carry_coordinate_reduced P' C' prev e m' N' i N' l pos hi hN' hl r
  have step := carry_column_prefix_succ (Γ := Δ) P' C' A' p' E' m' N'
  have read := entry_congr (source_column_at B' m' N' i hi) (.eqRefl l)
  have next := entry_congr (entry_congr (entry_congr step (.eqRefl i)) (.eqRefl N')) (.eqRefl l)
  have bound := lt_congr (read.eqTrans next).eqSymm (.eqRefl _) scale
  have remZero := (congrAp2 remF read (.eqRefl e)).eqTrans divisible
  simpa only [Δ, q', C', P', p', D', S', A', E', m', H', N', q, C, P, B', B, e, i, l, Syn.shift, subst_entry,
    subst_sourceColumn, subst_carryColumnPrefix, subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord,
    modulus, width, subst_fstT, subst_sndT, pw, subst_ap2, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
    Fin.succ_zero_eq_one] using Prf.andI bound remZero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnPrefixChosen
