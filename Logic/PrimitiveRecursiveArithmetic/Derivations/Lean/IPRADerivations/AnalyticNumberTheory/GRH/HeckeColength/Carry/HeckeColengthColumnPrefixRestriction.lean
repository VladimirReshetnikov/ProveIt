import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthColumnPrefixChosen
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthColumnDivisibility
import IPRADerivations.Foundations.BoundedSyntaxInduction

/-!
# All earlier restrictions survive the computed Hecke carrying prefix

The bounded induction fixes one column while the actual prefix advances.
When it reaches that column it establishes its scheduled restriction.
The later carries preserve the complete restriction at the same modulus.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnPrefixRestriction

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthColumnDivisibility (monic_scaled_carry_preserves_column)
open HeckeColengthColumnPrefix (carryColumnPrefix subst_carryColumnPrefix carry_column_prefix_succ)
open HeckeColengthColumnPrefixChosen (monic_prescribed_column_prefix_chosen)
open HeckeColengthColumnPrefixLive (monic_prescribed_column_prefix_live)
open HeckeColengthColumnPrefixReduced (divisible_source_column_matrix_congr)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord lift_monic_word_lt)
open HeckeColengthNormalizedColumn (divisibleSourceColumn subst_divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width order selectedMinor)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive raw_packet_tensor_unit_fields)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSelectedPivot (selected_minor_source_column_reduced)

set_option autoImplicit false
set_option maxHeartbeats 720000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def rowSyntax (q d b X : PTm k) : BFm k :=
  .all d (.and (.lt (entry (Syn.shift X) (var 0)) (Syn.shift q))
    (.eq (rem (entry (Syn.shift X) (var 0)) (Syn.shift b)) zero))

private def columnSyntax (q d b Z m : PTm k) : BFm k :=
  .all m (rowSyntax (Syn.shift q) (Syn.shift d) (Syn.shift b) (entry (Syn.shift Z) (var 0)))

private def keepsColumn (P C A p E m J N : PTm k) : Fm PTm k :=
  lt J N ⟶ le N m ⟶ divisibleSourceColumn (modulus P) (width P) (pw p (entry E J))
    (sourceColumn (carryColumnPrefix P C A p E m N) m J) m

ipra_subst keepsColumn [Fm.subst_imp, subst_lt, subst_le, modulus, width, subst_fstT, subst_sndT,
  subst_divisibleSourceColumn, pw, subst_ap2, subst_entry, subst_sourceColumn, subst_carryColumnPrefix]

private def keepSyntax (P C A p E m J N : PTm k) : BFm k :=
  .imp (.lt J N) (.imp (.le N m) (columnSyntax (modulus P) (width P) (pw p (entry E J))
    (sourceColumn (carryColumnPrefix P C A p E m N) m J) m))

private theorem keep_syntax (P C A p E m J N : PTm k) :
    formula (keepSyntax P C A p E m J N) = keepsColumn P C A p E m J N := rfl

private theorem advance_column (p D S A E m H J N : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (he : Γ ⊢[PRAAx] le (entry E J) (succ H)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one (sourceColumn A m zero) m) →
    (Γ ⊢[PRAAx] keepsColumn P C A p E m J N) →
    (Γ ⊢[PRAAx] keepsColumn P C A p E m J (succ N)) := by
  intro q C P first previous
  let Q := modulus P
  let d := width P
  let F := prescribedMonicWord p (succ H) D
  let b := pw p (entry E J)
  let t := pw p (monus (succ H) (entry E J))
  let before := carryColumnPrefix P C A p E m N
  let after := carryColumnPrefix P C A p E m (succ N)
  refine .impI (.impI ?_)
  let Δ := le (succ N) m :: lt J (succ N) :: Γ
  have within : Δ ⊢[PRAAx] le (succ N) m := Prf.hyp0
  have jseen : Δ ⊢[PRAAx] le J N := Order.le_of_lt_succ Prf.hyp1
  have hN : Δ ⊢[PRAAx] lt N m := within
  have hp : Γ ⊢[PRAAx] le two p := (prime_of_test hpc).andE₁
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have bPos := pw_one_le (le_trans le_one_two hp) (entry E J)
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have prec : Γ ⊢[PRAAx] Q ≐ b*t :=
    fields.andE₁.eqTrans ((congrAp2 powF (eq_add_of_le he) (.eqRefl p)).eqTrans (pw_add _ _ _))
  refine .orE (lt_or_le (Γ := Δ) J N) ?_ ?_
  · have priorJ : lt J N :: Δ ⊢[PRAAx] lt J N := Prf.hyp0
    have priorN : lt J N :: Δ ⊢[PRAAx] le N m := le_trans (le_succ_self N) within.wk
    have old := (previous.wk.wk.wk.impE priorJ).impE priorN
    have live := monic_prescribed_column_prefix_live (Γ := lt J N :: Δ) p D S A E m H N hpc.wk.wk.wk hD.wk.wk.wk
      found.wk.wk.wk hN.wk first.wk.wk.wk
    have stays := monic_scaled_carry_preserves_column q D F S before (pw p (entry E N)) m N J b t
      hq.wk.wk.wk hD.wk.wk.wk fit.wk.wk.wk (lt_of_lt_of_le priorJ priorN) bPos.wk.wk.wk prec.wk.wk.wk live old
    exact divisible_source_column_matrix_congr Q d b m (carry_column_prefix_succ P C A p E m N).eqSymm
      (.eqRefl J) stays
  · have same : le N J :: Δ ⊢[PRAAx] J ≐ N := le_antisymm jseen.wk Prf.hyp0
    have hJ : le N J :: Δ ⊢[PRAAx] lt J m := lt_congr same.eqSymm (.eqRefl m) hN.wk
    have enters := monic_prescribed_column_prefix_chosen p D S A E m H J hpc.wk.wk.wk hD.wk.wk.wk
      found.wk.wk.wk hJ he.wk.wk.wk first.wk.wk.wk
    have update : le N J :: Δ ⊢[PRAAx] carryColumnPrefix P C A p E m (succ J) ≐ after := by
      ipra_congr (carryColumnPrefix (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
        with [.eqRefl P, .eqRefl C, .eqRefl A, .eqRefl p, .eqRefl E, .eqRefl m, congrSucc same]
    exact divisible_source_column_matrix_congr Q d b m update (.eqRefl J) enters

/-- Every earlier prescribed restriction holds on the actual computed
matrix, provided that column's exponent fits the packet precision. -/
theorem monic_prescribed_column_prefix_restriction (p D S A E m H J N : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (he : Γ ⊢[PRAAx] le (entry E J) (succ H)) (hJ : Γ ⊢[PRAAx] lt J N) (hN : Γ ⊢[PRAAx] le N m) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let B := carryColumnPrefix P C A p E m N
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one (sourceColumn A m zero) m) →
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) (pw p (entry E J)) (sourceColumn B m J) m) := by
  intro q C P B first
  let p' := Syn.shift p
  let D' := Syn.shift D
  let S' := Syn.shift S
  let A' := Syn.shift A
  let E' := Syn.shift E
  let m' := Syn.shift m
  let H' := Syn.shift H
  let J' := Syn.shift J
  let q' := pw p' (succ H')
  let C' := monicProductWord q' D' (prescribedMonicWord p' (succ H') D')
  let P' := rawPacketFromTensor q' D' C' S'
  let i : PTm (k+1) := var 0
  let I := keepsColumn P' C' A' p' E' m' J' i
  let check := keepSyntax P' C' A' p' E' m' J' i
  have synth : formula check = I := keep_syntax P' C' A' p' E' m' J' i
  have upto : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine synth ▸ induction_at check N ?_ ?_
    · rw [synth]
      have base : Γ ⊢[PRAAx] keepsColumn P C A p E m J zero :=
        .impI (.impI (.botE _ (lt_irrefl zero _ (lt_of_le_of_lt (zero_le J) Prf.hyp1))))
      simpa only [I, q', C', P', p', D', S', A', E', m', H', J', i, subst_keepsColumn,
        subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2,
        ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using base
    · rw [synth]
      let Δ := I :: Γ.map Fm.shift
      have hpc' : Δ ⊢[PRAAx] le one (ap1 primeCode p') := by
        simpa only [Δ, p', Syn.shift, subst_ap1] using (Order.shift_one_le hpc).wk
      have found' : Δ ⊢[PRAAx] lt (firstMonicIrreducibleWord p' D') (pw p' D') := by
        simpa only [Δ, p', D', Syn.shift, pw, subst_ap2, subst_firstMonicIrreducibleWord] using (Order.shift_lt found).wk
      have he' : Δ ⊢[PRAAx] le (entry E' J') (succ H') := by
        simpa only [Δ, E', J', H', Syn.shift, subst_entry, ConciseIPRA.PTm.subst_succ] using (Order.shift_le he).wk
      have first' : Δ ⊢[PRAAx] divisibleSourceColumn (modulus P') (width P') one (sourceColumn A' m' zero) m' := by
        simpa only [Δ, p', D', H', S', A', m', q', C', P', P, C, q, Fm.shift, Syn.shift,
          subst_divisibleSourceColumn, subst_sourceColumn, subst_rawPacketFromTensor, subst_monicProductWord,
          subst_prescribedMonicWord, width, modulus, subst_fstT, subst_sndT, pw, subst_ap2, one,
          ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using first.shift.wk
      have next := advance_column p' D' S' A' E' m' H' J' i hpc' (Order.shift_one_le hD).wk found' he' first'
        (Prf.hyp0 : Δ ⊢[PRAAx] I)
      simpa only [I, q', C', P', p', D', S', A', E', m', H', J', i, subst_keepsColumn,
        subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2,
        ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using next
  have kept : Γ ⊢[PRAAx] keepsColumn P C A p E m J N := by
    simpa only [I, q', C', P', p', D', S', A', E', m', H', J', i, subst_keepsColumn,
      subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2,
      ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using upto
  exact (kept.impE hJ).impE hN

/-- The prescribed earlier restriction on the original packed selected
minor, with no supplied coordinate or pivot certificates. -/
theorem monic_prescribed_selected_column_prefix_restriction (p D S v W E H J N : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (he : Γ ⊢[PRAAx] le (entry E J) (succ H)) (hJ : Γ ⊢[PRAAx] lt J N) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let A := selectedMinor P v W
    let m := order P
    let B := carryColumnPrefix P C A p E m N
    (Γ ⊢[PRAAx] le N m) →
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) (pw p (entry E J)) (sourceColumn B m J) m) := by
  intro q C P A m B hN
  have qPos := raw_packet_modulus_positive q D C S (pw_one_le (le_trans le_one_two (prime_of_test hpc).andE₁) (succ H))
  have pos : Γ ⊢[PRAAx] lt zero m := lt_of_le_of_lt (zero_le J) (lt_of_lt_of_le hJ hN)
  exact monic_prescribed_column_prefix_restriction p D S A E m H J N hpc hD found he hJ hN
    (selected_minor_source_column_reduced P v W zero qPos pos)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnPrefixRestriction
