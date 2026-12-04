import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthRectangularPrefixPreserve
import IPRADerivations.Foundations.BoundedSyntaxInduction

/-! All previously carried original projection columns stay restricted. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRectangularRestriction

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord)
open HeckeColengthNormalizedColumn (divisibleSourceColumn subst_divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn)
open HeckeColengthRectangularPrefix (rectangularCoefficientPrefix subst_rectangularCoefficientPrefix)
open HeckeColengthRectangularPrefixPreserve (monic_rectangular_prefix_column_advance)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 680000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def rowSyntax (q d b X : PTm k) : BFm k :=
  .all d (.and (.lt (entry (Syn.shift X) (var 0)) (Syn.shift q))
    (.eq (rem (entry (Syn.shift X) (var 0)) (Syn.shift b)) zero))

private def columnSyntax (q d b Z m : PTm k) : BFm k :=
  .all m (rowSyntax (Syn.shift q) (Syn.shift d) (Syn.shift b) (entry (Syn.shift Z) (var 0)))

private def keepsColumn (P C A p E n r J N : PTm k) : Fm PTm k :=
  lt J N ⟶ le N r ⟶ divisibleSourceColumn (modulus P) (width P) (pw p (entry E J))
    (sourceColumn (residueMatrixProductRect P C (rectangularCoefficientPrefix P C A p E n r N) A n r) n J) n

ipra_subst keepsColumn [Fm.subst_imp, subst_lt, subst_le, modulus, width, subst_fstT, subst_sndT,
  subst_divisibleSourceColumn, pw, subst_ap2, subst_entry, subst_sourceColumn, subst_residueMatrixProductRect, subst_rectangularCoefficientPrefix]

private def keepSyntax (P C A p E n r J N : PTm k) : BFm k :=
  .imp (.lt J N) (.imp (.le N r) (columnSyntax (modulus P) (width P) (pw p (entry E J))
    (sourceColumn (residueMatrixProductRect P C (rectangularCoefficientPrefix P C A p E n r N) A n r) n J) n))

private theorem keep_syntax (P C A p E n r J N : PTm k) :
    formula (keepSyntax P C A p E n r J N) = keepsColumn P C A p E n r J N := rfl

private theorem advance_column (p D S A E n r H J N : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (he : Γ ⊢[PRAAx] le (entry E J) (succ H)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] keepsColumn P C A p E n r J N) →
    (Γ ⊢[PRAAx] keepsColumn P C A p E n r J (succ N)) := by
  intro q C P previous
  refine .impI (.impI ?_)
  let Δ := le (succ N) r :: lt J (succ N) :: Γ
  have within : Δ ⊢[PRAAx] le (succ N) r := Prf.hyp0
  have jseen : Δ ⊢[PRAAx] le J N := Order.le_of_lt_succ Prf.hyp1
  have hN : Δ ⊢[PRAAx] lt N r := within
  have hJ : Δ ⊢[PRAAx] lt J r := lt_of_le_of_lt jseen hN
  refine monic_rectangular_prefix_column_advance p D S A E n r H N J hpc.wk.wk hD.wk.wk
    found.wk.wk hN hJ he.wk.wk (.orE (lt_or_le (Γ := Δ) J N) ?_ ?_)
  · have priorN : lt J N :: Δ ⊢[PRAAx] le N r := le_trans (le_succ_self N) within.wk
    exact .orI₂ ((previous.wk.wk.wk.impE Prf.hyp0).impE priorN)
  · exact .orI₁ (le_antisymm Prf.hyp0 jseen.wk)

/-- Every earlier prescribed restriction holds on the actual computed
matrix, provided that column's exponent fits the packet precision. -/
theorem monic_rectangular_prefix_restriction (p D S A E n r H J N : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (he : Γ ⊢[PRAAx] le (entry E J) (succ H)) (hJ : Γ ⊢[PRAAx] lt J N) (hN : Γ ⊢[PRAAx] le N r) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let B := residueMatrixProductRect P C (rectangularCoefficientPrefix P C A p E n r N) A n r
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) (pw p (entry E J)) (sourceColumn B n J) n) := by
  intro q C P B
  let p' := Syn.shift p
  let D' := Syn.shift D
  let S' := Syn.shift S
  let A' := Syn.shift A
  let E' := Syn.shift E
  let n' := Syn.shift n
  let r' := Syn.shift r
  let H' := Syn.shift H
  let J' := Syn.shift J
  let q' := pw p' (succ H')
  let C' := monicProductWord q' D' (prescribedMonicWord p' (succ H') D')
  let P' := rawPacketFromTensor q' D' C' S'
  let i : PTm (k+1) := var 0
  let I := keepsColumn P' C' A' p' E' n' r' J' i
  let check := keepSyntax P' C' A' p' E' n' r' J' i
  have synth : formula check = I := keep_syntax P' C' A' p' E' n' r' J' i
  have upto : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine synth ▸ induction_at check N ?_ ?_
    · rw [synth]
      have base : Γ ⊢[PRAAx] keepsColumn P C A p E n r J zero :=
        .impI (.impI (.botE _ (lt_irrefl zero _ (lt_of_le_of_lt (zero_le J) Prf.hyp1))))
      simpa only [I, q', C', P', p', D', S', A', E', n', r', H', J', i, subst_keepsColumn,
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
      have next := advance_column p' D' S' A' E' n' r' H' J' i hpc' (Order.shift_one_le hD).wk found' he'
        (Prf.hyp0 : Δ ⊢[PRAAx] I)
      simpa only [I, q', C', P', p', D', S', A', E', n', r', H', J', i, subst_keepsColumn,
        subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2,
        ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using next
  have kept : Γ ⊢[PRAAx] keepsColumn P C A p E n r J N := by
    simpa only [I, q', C', P', p', D', S', A', E', n', r', H', J', i, subst_keepsColumn,
      subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2,
      ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using upto
  exact (kept.impE hJ).impE hN

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRectangularRestriction
