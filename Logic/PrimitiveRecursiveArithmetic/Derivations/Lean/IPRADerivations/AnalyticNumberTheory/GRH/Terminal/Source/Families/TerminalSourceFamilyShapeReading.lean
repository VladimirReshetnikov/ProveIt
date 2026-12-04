import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyTableReading
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalRecursiveSourceFamily

/-! # Specialize the memoized shapes to the finite source arrays -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyShapeReading

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Foundations
open MasterCertificate (entry entry_congr sequence subst_sequence)
open SequenceComposition (empty)
open RuntimePermutationWords (radixBody vectorBody data vector_at places)
open TerminalBorderingColumns (inputs subst_inputs)
open TerminalBorderingReading (read_eqb)
open TerminalSourceHeightWords (heightSpace heightRadix decodedHeights heightWord boundedHeights
  height_decode_canonical height_word_bound bounded_height_at subst_heightSpace subst_decodedHeights)
open TerminalSourceFamilyTable (shape horizon columns rowColours columnColours tableSize profile
  restoreRows familyAt familyTable)
open TerminalSourceFamilyStageReading (WordMember)
open TerminalSourceFamilyTableReading (PackedSourceFamily read_family_table_members member_congr)
open TerminalRecursiveSourceFamily (SourceShape assignment value heightAtCode sourceProfile restoredRows HeightWithin)
open TerminalSignedTableReading (constant_vector_sequence)
open StandardArithmetic (eval_pw eval_succ eval_sumF eval_inst2 eval_mul holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)

open scoped Fm BigOperators

set_option autoImplicit false
set_option maxHeartbeats 200000

/-- The original row and column colour lists, with the fixed numerical horizon and count. -/
def packedShape (S : SourceShape) : PTm 0 :=
  shape (num S.horizon) (num S.columns) S.rowColours S.columnColours

def packedHeight (S : SourceShape) (H : PTm 0) : PTm 0 :=
  heightWord (num S.horizon) (num S.columns) H

/-- Canonical bounded height codes include every computed shorter profile. -/
def ProfileValid (S : SourceShape) (H : PTm 0) : Prop :=
  (([] : List (Fm PTm 0)) ⊢[PRAAx] boundedHeights (num S.horizon) (num S.columns) H) ∧
    ∃ F : PTm 2, ∃ x : PTm 0, ([] : List (Fm PTm 0)) ⊢[PRAAx] H ≐ sequence F (num S.columns) x

variable {Γ : List (Fm PTm 0)}

theorem packed_horizon (S : SourceShape) : Γ ⊢[PRAAx] horizon (packedShape S) ≐ num S.horizon :=
  (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)

theorem packed_columns (S : SourceShape) : Γ ⊢[PRAAx] columns (packedShape S) ≐ num S.columns :=
  (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)

theorem packed_row_colours (S : SourceShape) : Γ ⊢[PRAAx] rowColours (packedShape S) ≐ S.rowColours :=
  (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)

theorem packed_column_colours (S : SourceShape) : Γ ⊢[PRAAx] columnColours (packedShape S) ≐ S.columnColours :=
  (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)

theorem source_table_size (S : SourceShape) :
    Γ ⊢[PRAAx] tableSize (packedShape S) ≐ heightSpace (num S.horizon) (num S.columns) := by
  unfold tableSize
  ipra_congr (heightSpace (var 0) (var 1) : PTm 2) with [packed_horizon S, packed_columns S]

/-- Normalize the decoded profile to the original source data. -/
theorem table_source_profile (S : SourceShape) (r : ℕ) (H : PTm 0) (h : ProfileValid S H) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] profile (packedShape S) (num r) (packedHeight S H) ≐
      sourceProfile S r H := by
  have hg : ([] : List (Fm PTm 0)) ⊢[PRAAx]
      decodedHeights (horizon (packedShape S)) (columns (packedShape S)) (packedHeight S H)
        ≐ decodedHeights (num S.horizon) (num S.columns) (packedHeight S H) := by
    ipra_congr (decodedHeights (var 0) (var 1) (var 2) : PTm 3) with
      [packed_horizon S, packed_columns S, .eqRefl _]
  have read := hg.eqTrans (height_decode_canonical (num S.horizon) (num S.columns) H h.1 h.2)
  unfold profile sourceProfile
  ipra_congr (inputs (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
    [packed_column_colours S, read, entry_congr (packed_row_colours S) (.eqRefl _),
      packed_columns S, packed_horizon S]

theorem table_source_rows (S : SourceShape) (r : ℕ) :
    Γ ⊢[PRAAx] restoreRows (packedShape S) (num r) ≐ restoredRows S r := by
  have read : Γ ⊢[PRAAx] restoreRows (packedShape S) (num r) ≐ sequence (var 1) (num S.columns) (num r) := by
    unfold restoreRows
    ipra_congr (sequence (var 1) (var 0) (var 1) : PTm 2) with [packed_columns S, .eqRefl _]
  exact read.eqTrans (constant_vector_sequence (N := S.columns) (num r)).eqSymm

theorem table_source_empty (S : SourceShape) :
    Γ ⊢[PRAAx] TerminalSourceFamilyTable.emptyFilling (packedShape S) ≐
      TerminalRecursiveSourceFamily.emptyFilling S := by
  have read : Γ ⊢[PRAAx] TerminalSourceFamilyTable.emptyFilling (packedShape S) ≐
      sequence empty (num S.columns) zero := by
    unfold TerminalSourceFamilyTable.emptyFilling
    ipra_congr (sequence empty (var 0) zero : PTm 1) with [packed_columns S]
  have emptyCodes (n : ℕ) : Γ ⊢[PRAAx] sequence empty (num n) zero ≐ sequence (var 1) (num n) empty := by
    apply SequenceComposition.sequence_congr_bounded
    refine .allI (.impI ?_)
    simp only [inst2, SequenceComposition.subst_empty, Syn.shift, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact .eqRefl _
  exact (read.eqTrans (emptyCodes S.columns)).eqTrans (constant_vector_sequence (N := S.columns) empty).eqSymm

theorem packed_height_bound (S : SourceShape) (H : PTm 0)
    (h : ([] : List (Fm PTm 0)) ⊢[PRAAx] boundedHeights (num S.horizon) (num S.columns) H) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] lt (packedHeight S H) (tableSize (packedShape S)) :=
  lt_congr (.eqRefl _) (source_table_size S).eqSymm (height_word_bound _ _ _ h)

theorem packed_height_zero_iff (S : SourceShape) (H : PTm 0) :
    value (packedHeight S H) = 0 ↔ ∀ j : Fin S.columns, heightAtCode H j.val = 0 := by
  let R := heightRadix (num S.horizon : PTm 0)
  have expand : termValue (packedHeight S H) assignment =
      ∑ j ∈ Finset.range S.columns, heightAtCode H j * (S.horizon + 1) ^ j := by
    rw [packedHeight, heightWord, eval_sumF, eval_numeral]
    apply Finset.sum_congr rfl
    intro j _
    have read := eval_inst2 (MixedRadix.dP radixBody vectorBody) (num j) (data R H) assignment
    rw [eval_numeral, MixedRadix.inst2_dP, eval_mul] at read
    rw [← read, StandardArithmetic.eval_eq assignment (vector_at H R (num j)),
      StandardArithmetic.eval_eq assignment (places R H (num j)), eval_pw, eval_numeral]
    simp only [heightAtCode, value, R, heightRadix, eval_succ, eval_numeral]
  change termValue (packedHeight S H) assignment = 0 ↔ _
  rw [expand, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro h j
    exact (Nat.mul_eq_zero.mp (h j.val (Finset.mem_range.mpr j.isLt))).resolve_right
      (Nat.ne_of_gt (Nat.pow_pos (Nat.zero_lt_succ _)))
  · intro h j hj
    rw [h ⟨j, Finset.mem_range.mp hj⟩, Nat.zero_mul]

/-- The certified profile reads as a shape within its horizon. -/
theorem profile_valid_within (S : SourceShape) (H : PTm 0) (h : ProfileValid S H) :
    HeightWithin S H := by
  intro j
  have proof : ([] : List (Fm PTm 0)) ⊢[PRAAx] lt (num j.val) (num S.columns) ⟶
      lt (entry H (num j.val)) (heightRadix (num S.horizon)) :=
    .impI (bounded_height_at _ _ _ _ h.1.wk Prf.hyp0)
  have hb := (holds_lt _ _ assignment).1 (naturalTerms_sound proof assignment (by simp)
    ((holds_lt _ _ assignment).2 (by simpa only [eval_numeral] using j.isLt)))
  simpa only [heightAtCode, value, heightRadix, eval_succ, eval_numeral, Nat.lt_succ_iff] using hb

/-- Membership in the packed source recurrence respects the exact
primitive-recursive address equality. -/
theorem packed_model_address_congr (S A B : PTm 0) (r v : ℕ)
    (h : ([] : List (Fm PTm 0)) ⊢[PRAAx] A ≐ B)
    (ha : value A < value (tableSize S)) :
    PackedSourceFamily S assignment r A v ↔ PackedSourceFamily S assignment r B v := by
  have hb : value B < value (tableSize S) := by
    change termValue B assignment < termValue (tableSize S) assignment
    rw [← StandardArithmetic.eval_eq assignment h]
    exact ha
  have same : ([] : List (Fm PTm 0)) ⊢[PRAAx] familyAt S (num r) A ≐ familyAt S (num r) B :=
    entry_congr (.eqRefl (familyTable S (num r))) h
  exact (read_family_table_members S A assignment r v ha).symm.trans
    ((member_congr _ _ assignment v (StandardArithmetic.eval_eq assignment same)).trans
      (read_family_table_members S B assignment r v hb))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyShapeReading
