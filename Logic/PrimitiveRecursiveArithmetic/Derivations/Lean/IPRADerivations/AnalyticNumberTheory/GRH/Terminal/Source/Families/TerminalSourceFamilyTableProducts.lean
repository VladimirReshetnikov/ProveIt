import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyShapeReading
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalRecursiveSourceProducts

/-! # The computed table has the recursive source family and its independence -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyTableProducts

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalBorderingColumns (heightBound columnCount shorterHeights shorter_heights_sequence
  input_column_count input_height_bound subst_heightBound subst_columnCount subst_shorterHeights)
open TerminalBorderingFillings (borderFilling subst_borderFilling)
open TerminalBorderingLeadingTerm (prefixMinor)
open TerminalInterlacingWords (interlacingWords interlacingCount subst_interlacingWords subst_interlacingCount)
open TerminalSourceHeightWords (heightWord subst_heightWord)
open TerminalSourceFamilyTable (tableSize profile childAddress restoreRows familyAt)
open TerminalSourceFamilyTableBounds (shortened_profile_bounded child_address_bounded)
open TerminalSourceFamilyStageReading (WordMember border_value_congr)
open TerminalSourceFamilyTableReading (PackedSourceFamily read_family_table_members)
open TerminalSourceFamilyShapeReading (packedShape packedHeight ProfileValid table_source_profile
  table_source_rows table_source_empty packed_height_bound packed_height_zero_iff packed_model_address_congr
  profile_valid_within)
open TerminalRecursiveSourceFamily (SourceShape assignment value rowAt branchWord sourceProfile
  restoredRows recursiveFamily)
open TerminalRecursiveSourceProducts (FamilyMember sourceProduct recursive_family_independent
  SourceCoefficientReduction recursive_family_spans)
open StandardArithmetic (holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open RuntimeDeterminantPermutationReading (eval_entry)

open scoped Fm BigOperators

set_option autoImplicit false
set_option maxHeartbeats 300000

private theorem recursive_succ_members (S : SourceShape) (r : ℕ) (H : PTm 0) (v : ℕ) :
    (∃ P ∈ recursiveFamily S (r + 1) H, value P = v) ↔
      let p := sourceProfile S r H
      ∃ b < value (interlacingCount p), ∃ P ∈ recursiveFamily S r
          (shorterHeights p (entry (interlacingWords p) (num b))),
        value (borderFilling p (entry (interlacingWords p) (num b)) (restoredRows S r) P) = v := by
  let p := sourceProfile S r H
  constructor
  · rintro ⟨Q, mem, rfl⟩
    change Q ∈ (List.finRange (value (interlacingCount p))).flatMap
      (fun b => (recursiveFamily S r (shorterHeights p (branchWord p b))).map
        (borderFilling p (branchWord p b) (restoredRows S r))) at mem
    obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp mem
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hb
    exact ⟨b.val, b.isLt, P, hP, rfl⟩
  · rintro ⟨b, hb, P, hP, rfl⟩
    refine ⟨_, ?_, rfl⟩
    change _ ∈ (List.finRange (value (interlacingCount p))).flatMap
      (fun b => (recursiveFamily S r (shorterHeights p (branchWord p b))).map
        (borderFilling p (branchWord p b) (restoredRows S r)))
    exact List.mem_flatMap.mpr ⟨⟨b, hb⟩, by simp, List.mem_map.mpr ⟨P, hP, rfl⟩⟩

private theorem source_child_valid (S : SourceShape) (r : ℕ) (H w : PTm 0) (h : ProfileValid S H) :
    ProfileValid S (shorterHeights (sourceProfile S r H) w) :=
  ⟨shortened_profile_bounded _ _ _ _ _ _ h.1,
    shorter_heights_sequence _ _ _ (input_column_count _ _ _ _ _)⟩

/-- The packed recurrence has exactly the numerical filling codes of
the original standard-model recursive list. -/
theorem packed_family_is_source (S : SourceShape) (r : ℕ) (H : PTm 0) (v : ℕ)
    (h : ProfileValid S H) :
    PackedSourceFamily (packedShape S) assignment r (packedHeight S H) v ↔
      ∃ P ∈ recursiveFamily S r H, value P = v := by
  induction r generalizing H v with
  | zero =>
    change (value (packedHeight S H) = 0 ∧ value (TerminalSourceFamilyTable.emptyFilling (packedShape S)) = v) ↔ _
    rw [packed_height_zero_iff S H]
    have eq : value (TerminalSourceFamilyTable.emptyFilling (packedShape S)) =
        value (TerminalRecursiveSourceFamily.emptyFilling S) :=
      StandardArithmetic.eval_eq assignment (table_source_empty S)
    rw [eq]
    by_cases hz : ∀ j : Fin S.columns, TerminalRecursiveSourceFamily.heightAtCode H j.val = 0
    · simp [recursiveFamily, hz]
    · simp [recursiveFamily, hz]
  | succ r ih =>
    let p := sourceProfile S r H
    let q := profile (packedShape S) (num r) (packedHeight S H)
    let ex (P : PTm 0) (b : ℕ) := entry (interlacingWords P) (num b)
    let rows := restoreRows (packedShape S) (num r)
    have pq : ([] : List (Fm PTm 0)) ⊢[PRAAx] q ≐ p := table_source_profile S r H h
    have counts : value (interlacingCount q) = value (interlacingCount p) := by
      apply StandardArithmetic.eval_eq assignment
      ipra_congr (interlacingCount (var 0) : PTm 1) with [pq]
    rw [recursive_succ_members]
    change (∃ b < value (interlacingCount q), ∃ x,
      PackedSourceFamily (packedShape S) assignment r (childAddress q (ex q b)) x ∧
        value (borderFilling q (ex q b) rows (num x)) = v) ↔
      (∃ b < value (interlacingCount p), ∃ P ∈ recursiveFamily S r (shorterHeights p (ex p b)),
        value (borderFilling p (ex p b) (restoredRows S r) P) = v)
    rw [counts]
    apply exists_congr
    intro b
    apply and_congr_right
    intro _
    let w := ex p b
    let w' := ex q b
    let H' := shorterHeights p w
    have wEq : ([] : List (Fm PTm 0)) ⊢[PRAAx] w' ≐ w := by
      unfold w' w ex
      ipra_congr (entry (interlacingWords (var 0)) (var 1) : PTm 2) with [pq, .eqRefl _]
    have hL : ([] : List (Fm PTm 0)) ⊢[PRAAx] heightBound p ≐ num S.horizon :=
      input_height_bound _ _ _ _ _
    have hN : ([] : List (Fm PTm 0)) ⊢[PRAAx] columnCount p ≐ num S.columns :=
      input_column_count _ _ _ _ _
    have address : ([] : List (Fm PTm 0)) ⊢[PRAAx] childAddress q w' ≐ packedHeight S H' := by
      have read : ([] : List (Fm PTm 0)) ⊢[PRAAx] childAddress q w' ≐
          heightWord (heightBound p) (columnCount p) H' := by
        unfold childAddress H'
        ipra_congr (heightWord (heightBound (var 0)) (columnCount (var 0))
          (shorterHeights (var 0) (var 1)) : PTm 2) with [pq, wEq]
      refine read.eqTrans ?_
      unfold packedHeight
      ipra_congr (heightWord (var 0) (var 1) (var 2) : PTm 3) with [hL, hN, .eqRefl H']
    have safe : value (childAddress q w') < value (tableSize (packedShape S)) :=
      (holds_lt _ _ assignment).1 (naturalTerms_sound
        (child_address_bounded (Γ := []) (packedShape S) (num r) (packedHeight S H) w') assignment (by simp))
    have child (x : ℕ) :=
      (packed_model_address_congr (packedShape S) _ _ r x address safe).trans
        (ih H' x (source_child_valid S r H w h))
    have lifted (P : PTm 0) : value (borderFilling q w' rows P) =
        value (borderFilling p w (restoredRows S r) P) := by
      apply StandardArithmetic.eval_eq assignment
      ipra_congr (borderFilling (var 0) (var 1) (var 2) (var 3) : PTm 4) with
        [pq, wEq, table_source_rows S r, .eqRefl P]
    constructor
    · rintro ⟨x, hx, out⟩
      obtain ⟨P, mem, code⟩ := (child x).1 hx
      refine ⟨P, mem, ?_⟩
      exact (border_value_congr p w (restoredRows S r) P (num x) assignment
        (code.trans (eval_numeral x assignment).symm)).trans ((lifted (num x)).symm.trans out)
    · rintro ⟨P, mem, out⟩
      let x := value P
      refine ⟨x, (child x).2 ⟨P, mem, rfl⟩, ?_⟩
      exact (lifted (num x)).trans ((border_value_congr p w (restoredRows S r) (num x) P assignment
        (eval_numeral x assignment)).trans out)

/-- Exactly the original recursive members appear in the actual compiled table cell. -/
theorem compiled_family_is_source (S : SourceShape) (r : ℕ) (H : PTm 0) (v : ℕ)
    (h : ProfileValid S H) :
    WordMember assignment (familyAt (packedShape S) (num r) (packedHeight S H)) v ↔
      ∃ P ∈ recursiveFamily S r H, value P = v :=
  (read_family_table_members _ _ assignment r v ((holds_lt _ _ assignment).1
    (naturalTerms_sound (packed_height_bound S H h.1) assignment (by simp)))).trans
      (packed_family_is_source S r H v h)

private theorem source_product_value_congr (R : Type) [CommRing R] (S : SourceShape) (H P Q : PTm 0)
    (same : value P = value Q) :
    sourceProduct R S H P = sourceProduct R S H Q := by
  unfold sourceProduct
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  funext i
  simp only [rowAt, value, eval_entry, same]

/-- The products represented by the actual output of the one-PR table
are independent over every commutative ring. -/
theorem compiled_family_independent (R : Type) [CommRing R] (S : SourceShape) (r : ℕ) (H : PTm 0)
    (h : ProfileValid S H) :
    LinearIndependent R (fun i : {v // WordMember assignment
      (familyAt (packedShape S) (num r) (packedHeight S H)) v} => sourceProduct R S H (num i.val)) := by
  classical
  have repr (i : {v // WordMember assignment (familyAt (packedShape S) (num r) (packedHeight S H)) v}) :
      ∃ j : FamilyMember S r H, value j.val = i.val := by
    obtain ⟨P, mem, eq⟩ := (compiled_family_is_source S r H i.val h).1 i.property
    exact ⟨⟨P, mem⟩, eq⟩
  choose f hf using repr
  have injective : Function.Injective f := by
    intro i j eq
    exact Subtype.ext ((hf i).symm.trans (eq ▸ hf j))
  have independent := (recursive_family_independent R S r H).comp f injective
  have same : (fun i => sourceProduct R S H (num i.val)) =
      (fun i : FamilyMember S r H => sourceProduct R S H i.val) ∘ f := by
    funext i
    exact source_product_value_congr R S H (num i.val) (f i).val
      ((eval_numeral i.val assignment).trans (hf i).symm)
  rwa [same]

/-- The compiled family inherits the spanning conclusion under the same
source submodule reduction hypotheses. -/
theorem compiled_family_spans (R : Type) [CommRing R] (S : SourceShape)
    (A : SourceCoefficientReduction R S) (r : ℕ) (H : PTm 0) (h : ProfileValid S H) :
    A.space r H ≤ Submodule.span R (Set.range
      fun i : {v // WordMember assignment (familyAt (packedShape S) (num r) (packedHeight S H)) v} =>
        sourceProduct R S H (num i.val)) := by
  refine (recursive_family_spans R S A r H (profile_valid_within S H h)).trans (Submodule.span_mono ?_)
  rintro _ ⟨i, rfl⟩
  let v := value i.val
  have mem := (compiled_family_is_source S r H v h).2 ⟨i.val, i.property, rfl⟩
  refine ⟨⟨v, mem⟩, ?_⟩
  exact source_product_value_congr R S H (num v) i.val (eval_numeral v assignment)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyTableProducts
