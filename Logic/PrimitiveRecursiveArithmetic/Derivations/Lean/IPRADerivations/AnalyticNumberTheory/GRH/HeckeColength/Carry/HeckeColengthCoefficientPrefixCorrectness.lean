import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCoefficientPrefixAction
import IPRADerivations.Foundations.BoundedSyntaxInduction

/-!
# The cumulative coefficient witness acts as the original carrying prefix

The action invariant is a bounded matrix-coordinate comparison. Its
successor uses associativity of the same packed residue multiplication.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCoefficientPrefixCorrectness

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthCoefficientPrefix (carryCoefficientPrefix subst_carryCoefficientPrefix)
open HeckeColengthCoefficientPrefixAction (monic_coefficient_prefix_zero_action_at monic_coefficient_prefix_successor_action_at)
open HeckeColengthColumnPrefix (carryColumnPrefix subst_carryColumnPrefix)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord lift_monic_word_lt)
open HeckeColengthNormalizedColumn (divisibleSourceColumn subst_divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width order selectedMinor)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueMatrixCongruence (equalResidueMatrices subst_equalResidueMatrices)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct subst_residueMatrixProduct)
open HeckeColengthResidueMatrixRelation (shiftThree matrixEntryContext matrix_entry_hyp matrix_entry_row_bound
  matrix_entry_column_bound matrix_entry_digit_bound equal_residue_matrices_intro residueMatrixEqualitySyntax residue_matrix_equality_syntax)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSelectedPivot (selected_minor_source_column_reduced)

set_option autoImplicit false
set_option maxHeartbeats 740000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def prefixAction (P C A p E m N : PTm k) : Fm PTm k :=
  le N m ⟶ equalResidueMatrices (modulus P) (width P) m
    (residueMatrixProduct P C (carryCoefficientPrefix P C A p E m N) A m) (carryColumnPrefix P C A p E m N)

ipra_subst prefixAction [Fm.subst_imp, subst_le, subst_equalResidueMatrices, subst_residueMatrixProduct,
  subst_carryCoefficientPrefix, subst_carryColumnPrefix, modulus, width, subst_fstT, subst_sndT]

private def prefixActionSyntax (P C A p E m N : PTm k) : BFm k :=
  .imp (.le N m) (residueMatrixEqualitySyntax (modulus P) (width P) m
    (residueMatrixProduct P C (carryCoefficientPrefix P C A p E m N) A m) (carryColumnPrefix P C A p E m N))

private theorem prefix_action_syntax (P C A p E m N : PTm k) :
    formula (prefixActionSyntax P C A p E m N) = prefixAction P C A p E m N := rfl

private theorem initial_action (q D F S A p E m : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    Γ ⊢[PRAAx] prefixAction P C A p E m zero := by
  intro C P
  refine .impI ?_
  let Δ₀ := le zero m :: Γ
  refine equal_residue_matrices_intro (modulus P) (width P) m _ _ ?_
  let Δ := matrixEntryContext (width P) m Δ₀
  let q' := shiftThree q
  let D' := shiftThree D
  let F' := shiftThree F
  let S' := shiftThree S
  let A' := shiftThree A
  let p' := shiftThree p
  let E' := shiftThree E
  let m' := shiftThree m
  let C' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' C' S'
  have hq' : Δ ⊢[PRAAx] le two q' := by
    simpa only [Δ, q', shiftThree, Fm.shift, Syn.shift, subst_le, two, one, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using matrix_entry_hyp (width P) m hq.wk
  have hD' : Δ ⊢[PRAAx] le one D' := by
    simpa only [Δ, D', shiftThree, Fm.shift, Syn.shift, subst_le, one, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using matrix_entry_hyp (width P) m hD.wk
  have hF' : Δ ⊢[PRAAx] lt F' (pw q' D') := by
    simpa only [Δ, F', q', D', shiftThree, Fm.shift, Syn.shift, subst_lt, pw, subst_ap2] using matrix_entry_hyp (width P) m hF.wk
  have digit : Δ ⊢[PRAAx] lt (var 0) (width P') := by
    simpa only [Δ, q', D', F', S', P', C', P, C, shiftThree, Syn.shift, width, subst_fstT, subst_sndT,
      subst_rawPacketFromTensor, subst_monicProductWord] using matrix_entry_digit_bound (Γ := Δ₀) (width P) m
  have read := monic_coefficient_prefix_zero_action_at q' D' F' S' A' p' E' m' (var 2) (var 1) (var 0) hq' hD' hF'
    (matrix_entry_row_bound (Γ := Δ₀) (width P) m) (matrix_entry_column_bound (Γ := Δ₀) (width P) m) digit
  have pos := raw_packet_modulus_positive q' D' C' S' (le_trans le_one_two hq')
  simpa only [Δ, q', D', F', S', P', C', A', p', E', m', P, C, shiftThree, Syn.shift, modulus,
    subst_fstT, subst_sndT, subst_rawPacketFromTensor, subst_monicProductWord, subst_residueMatrixProduct,
    subst_carryCoefficientPrefix, subst_carryColumnPrefix, rem, ConciseIPRA.PTm.subst_zero] using
    rem_eq_of_eq_rem (Common.pos_of_one_le pos) read

private theorem advance_action (p D S A E m H N : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one (sourceColumn A m zero) m) →
    (Γ ⊢[PRAAx] prefixAction P C A p E m N) →
    (Γ ⊢[PRAAx] prefixAction P C A p E m (succ N)) := by
  intro q C P first previous
  refine .impI ?_
  let Δ₀ := le (succ N) m :: Γ
  have hN : Δ₀ ⊢[PRAAx] lt N m := Prf.hyp0
  have oldInRange : Δ₀ ⊢[PRAAx] le N m := le_trans (le_succ_self N) hN
  let K := carryCoefficientPrefix P C A p E m N
  let X := carryColumnPrefix P C A p E m N
  have old : Δ₀ ⊢[PRAAx] equalResidueMatrices (modulus P) (width P) m (residueMatrixProduct P C K A m) X :=
    previous.wk.impE oldInRange
  refine equal_residue_matrices_intro (modulus P) (width P) m _ _ ?_
  let Δ := matrixEntryContext (width P) m Δ₀
  let p' := shiftThree p
  let D' := shiftThree D
  let S' := shiftThree S
  let A' := shiftThree A
  let E' := shiftThree E
  let m' := shiftThree m
  let H' := shiftThree H
  let N' := shiftThree N
  let q' := pw p' (succ H')
  let C' := monicProductWord q' D' (prescribedMonicWord p' (succ H') D')
  let P' := rawPacketFromTensor q' D' C' S'
  let K' := carryCoefficientPrefix P' C' A' p' E' m' N'
  let X' := carryColumnPrefix P' C' A' p' E' m' N'
  have hpc' : Δ ⊢[PRAAx] le one (ap1 primeCode p') := by
    simpa only [Δ, p', shiftThree, Fm.shift, Syn.shift, subst_le, subst_ap1, one, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using matrix_entry_hyp (width P) m hpc.wk
  have hD' : Δ ⊢[PRAAx] le one D' := by
    simpa only [Δ, D', shiftThree, Fm.shift, Syn.shift, subst_le, one, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using matrix_entry_hyp (width P) m hD.wk
  have found' : Δ ⊢[PRAAx] lt (firstMonicIrreducibleWord p' D') (pw p' D') := by
    simpa only [Δ, p', D', shiftThree, Fm.shift, Syn.shift, subst_lt, pw, subst_ap2,
      subst_firstMonicIrreducibleWord] using matrix_entry_hyp (width P) m found.wk
  have hN' : Δ ⊢[PRAAx] lt N' m' := by
    simpa only [Δ, N', m', shiftThree, Fm.shift, Syn.shift, subst_lt] using matrix_entry_hyp (width P) m hN
  have first' : Δ ⊢[PRAAx] divisibleSourceColumn (modulus P') (width P') one (sourceColumn A' m' zero) m' := by
    simpa only [Δ, p', D', S', A', m', H', q', C', P', q, C, P, shiftThree, Fm.shift, Syn.shift,
      subst_divisibleSourceColumn, subst_sourceColumn, subst_rawPacketFromTensor, subst_monicProductWord,
      subst_prescribedMonicWord, modulus, width, subst_fstT, subst_sndT, pw, subst_ap2,
      one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using matrix_entry_hyp (width P) m first.wk
  have previous' : Δ ⊢[PRAAx] equalResidueMatrices (modulus P') (width P') m' (residueMatrixProduct P' C' K' A' m') X' := by
    simpa only [Δ, p', D', S', A', E', m', H', N', q', C', P', K', X', q, C, P, K, X, shiftThree, Fm.shift, Syn.shift,
      subst_equalResidueMatrices, subst_residueMatrixProduct, subst_carryCoefficientPrefix, subst_carryColumnPrefix,
      subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord, modulus, width,
      subst_fstT, subst_sndT, pw, subst_ap2, ConciseIPRA.PTm.subst_succ] using matrix_entry_hyp (width P) m old
  have digit : Δ ⊢[PRAAx] lt (var 0) (width P') := by
    simpa only [Δ, q', p', H', D', S', P', C', P, C, q, shiftThree, Syn.shift, width, subst_fstT, subst_sndT,
      subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2,
      ConciseIPRA.PTm.subst_succ] using matrix_entry_digit_bound (Γ := Δ₀) (width P) m
  have read := monic_coefficient_prefix_successor_action_at p' D' S' A' E' m' H' N' (var 2) (var 1) (var 0)
    hpc' hD' found' hN' (matrix_entry_row_bound (Γ := Δ₀) (width P) m)
    (matrix_entry_column_bound (Γ := Δ₀) (width P) m) first' previous' digit
  simpa only [Δ, p', D', S', A', E', m', H', N', P', C', q', P, C, q, shiftThree, Syn.shift,
    subst_residueMatrixProduct, subst_carryCoefficientPrefix, subst_carryColumnPrefix, subst_rawPacketFromTensor,
    subst_monicProductWord, subst_prescribedMonicWord, modulus, subst_fstT, subst_sndT, pw, rem, subst_ap2,
    ConciseIPRA.PTm.subst_succ] using congrAp2 remF read (.eqRefl (modulus P'))

/-- The cumulative coefficient matrix acts on the given original residue
matrix as the actual computed carrying prefix. -/
theorem monic_coefficient_prefix_action (p D S A E m H N : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (hN : Γ ⊢[PRAAx] le N m) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let K := carryCoefficientPrefix P C A p E m N
    let X := carryColumnPrefix P C A p E m N
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one (sourceColumn A m zero) m) →
    (Γ ⊢[PRAAx] equalResidueMatrices (modulus P) (width P) m (residueMatrixProduct P C K A m) X) := by
  intro q C P K X first
  let p' := Syn.shift p
  let D' := Syn.shift D
  let S' := Syn.shift S
  let A' := Syn.shift A
  let E' := Syn.shift E
  let m' := Syn.shift m
  let H' := Syn.shift H
  let q' := pw p' (succ H')
  let C' := monicProductWord q' D' (prescribedMonicWord p' (succ H') D')
  let P' := rawPacketFromTensor q' D' C' S'
  let i : PTm (k+1) := var 0
  let I := prefixAction P' C' A' p' E' m' i
  let check := prefixActionSyntax P' C' A' p' E' m' i
  have synth : formula check = I := prefix_action_syntax P' C' A' p' E' m' i
  have upto : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine synth ▸ induction_at check N ?_ ?_
    · rw [synth]
      have hp : Γ ⊢[PRAAx] le two p := (prime_of_test hpc).andE₁
      have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
      have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
      have base := initial_action q D (prescribedMonicWord p (succ H) D) S A p E m hq hD fit
      simpa only [I, q', C', P', p', D', S', A', E', m', H', i, subst_prefixAction,
        subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2,
        ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using base
    · rw [synth]
      let Δ := I :: Γ.map Fm.shift
      have hpc' : Δ ⊢[PRAAx] le one (ap1 primeCode p') := by
        simpa only [Δ, p', Syn.shift, subst_ap1] using (Order.shift_one_le hpc).wk
      have found' : Δ ⊢[PRAAx] lt (firstMonicIrreducibleWord p' D') (pw p' D') := by
        simpa only [Δ, p', D', Syn.shift, pw, subst_ap2, subst_firstMonicIrreducibleWord] using (Order.shift_lt found).wk
      have first' : Δ ⊢[PRAAx] divisibleSourceColumn (modulus P') (width P') one (sourceColumn A' m' zero) m' := by
        simpa only [Δ, p', D', H', S', A', m', q', C', P', P, C, q, Fm.shift, Syn.shift,
          subst_divisibleSourceColumn, subst_sourceColumn, subst_rawPacketFromTensor, subst_monicProductWord,
          subst_prescribedMonicWord, width, modulus, subst_fstT, subst_sndT, pw, subst_ap2, one,
          ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using first.shift.wk
      have next := advance_action p' D' S' A' E' m' H' i hpc' (Order.shift_one_le hD).wk found' first'
        (Prf.hyp0 : Δ ⊢[PRAAx] I)
      simpa only [I, q', C', P', p', D', S', A', E', m', H', i, subst_prefixAction,
        subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2,
        ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using next
  have kept : Γ ⊢[PRAAx] prefixAction P C A p E m N := by
    simpa only [I, q', C', P', p', D', S', A', E', m', H', i, subst_prefixAction,
      subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2,
      ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using upto
  exact kept.impE hN

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCoefficientPrefixCorrectness
