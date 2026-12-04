import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyTableBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyStageReading

/-!
# The exact membership recurrence of the compiled source table

A member is read at a live index of the actual table cell. The reading
recurses on the row count. At a successor stage it reads a child in the
previous table at the precise address of the shortened profile.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyTableReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue term_subst naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalBorderingFillings (borderFilling)
open TerminalBorderingReading (read_eqb)
open TerminalInterlacingWords (interlacingCount interlacingWords)
open TerminalSourceFamilyStage (nextFamily)
open TerminalSourceFamilyStageReading (WordMember read_next_family_members)
open TerminalSourceFamilyTable (profile restoreRows tableSize seedCell emptyFilling childAt childTable
  childAddress familyAt familyTable stageCell family_at_zero family_at_succ seed_cell_length
  seed_cell_at child_table_at)
open TerminalSourceFamilyTableBounds (child_address_bounded)
open StandardArithmetic (eval_zero holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open RuntimeDeterminantPermutationReading (eval_entry)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 300000

variable {k : ℕ}

theorem member_congr (A B : PTm k) (e : Fin k → ℕ) (v : ℕ)
    (h : termValue A e = termValue B e) :
    WordMember e A v ↔ WordMember e B v := by
  have read_length (P : PTm k) :
      termValue (length P) e = termValue (fstT (var 0 : PTm 1)) (fun _ => termValue P e) := by
    rw [← term_subst]
    simp only [length, subst_fstT, Syn.subst_var]
  have len : termValue (length A) e = termValue (length B) e := by rw [read_length, read_length, h]
  unfold WordMember
  apply exists_congr
  intro i
  rw [len, eval_entry, eval_entry, h]

private theorem read_seed_members (S c : PTm k) (e : Fin k → ℕ) (v : ℕ) :
    WordMember e (seedCell S c) v ↔ termValue c e = 0 ∧ termValue (emptyFilling S) e = v := by
  have len : termValue (length (seedCell S c)) e = if termValue c e = 0 then 1 else 0 := by
    rw [StandardArithmetic.eval_eq e (seed_cell_length S c), read_eqb, eval_zero]
  have single (i : ℕ) (hi : i < termValue (length (seedCell S c)) e) :
      termValue (entry (seedCell S c) (num i)) e = termValue (emptyFilling S) e := by
    have prf : ([] : List (Fm PTm k)) ⊢[PRAAx] lt (num i) (eqb c zero) ⟶
        entry (seedCell S c) (num i) ≐ emptyFilling S :=
      .impI (seed_cell_at S c (num i) Prf.hyp0)
    refine naturalTerms_sound prf e (by simp) ((holds_lt _ _ e).2 ?_)
    rw [← StandardArithmetic.eval_eq e (seed_cell_length S c), eval_numeral]
    exact hi
  by_cases zero : termValue c e = 0
  · simp only [zero, true_and]
    constructor
    · rintro ⟨i, hi, eq⟩
      exact (single i hi).symm.trans eq
    · intro eq
      have hi : 0 < termValue (length (seedCell S c)) e := by rw [len, if_pos zero]; omega
      exact ⟨0, hi, (single 0 hi).trans eq⟩
  · simp only [zero, false_and, iff_false]
    rintro ⟨i, hi, _⟩
    rw [len, if_neg zero] at hi
    exact Nat.not_lt_zero _ hi

/-- The numerical source family is formed by following the retained
exponent ordinals and using the decoded shorter profile at each child. -/
def PackedSourceFamily (S : PTm k) (e : Fin k → ℕ) : ℕ → PTm k → ℕ → Prop
  | 0, c, v => termValue c e = 0 ∧ termValue (emptyFilling S) e = v
  | r + 1, c, v =>
    let p := profile S (num r) c
    ∃ b < termValue (interlacingCount p) e, ∃ x,
      let w := entry (interlacingWords p) (num b)
      PackedSourceFamily S e r (childAddress p w) x ∧
        termValue (borderFilling p w (restoreRows S (num r)) (num x)) e = v

/-- The actual primitive-recursive family table implements its whole
numerical membership recurrence, in both directions. -/
theorem read_family_table_members (S c : PTm k) (e : Fin k → ℕ) (r v : ℕ)
    (hc : termValue c e < termValue (tableSize S) e) :
    WordMember e (familyAt S (num r) c) v ↔ PackedSourceFamily S e r c v := by
  induction r generalizing c v with
  | zero =>
    have proof : ([] : List (Fm PTm k)) ⊢[PRAAx] lt c (tableSize S) ⟶
        familyAt S zero c ≐ seedCell S c :=
      .impI (family_at_zero S c Prf.hyp0)
    have read : termValue (familyAt S zero c) e = termValue (seedCell S c) e :=
      naturalTerms_sound proof e (by simp) ((holds_lt _ _ e).2 hc)
    exact (member_congr _ _ e v read).trans (read_seed_members S c e v)
  | succ r ih =>
    let p := profile S (num r) c
    let T := familyTable S (num r)
    let X := restoreRows S (num r)
    have proof : ([] : List (Fm PTm k)) ⊢[PRAAx] lt c (tableSize S) ⟶
        familyAt S (num (r + 1)) c ≐ nextFamily p X (childTable T p) :=
      .impI (family_at_succ S (num r) c Prf.hyp0)
    have read : termValue (familyAt S (num (r + 1)) c) e = termValue (nextFamily p X (childTable T p)) e :=
      naturalTerms_sound proof e (by simp) ((holds_lt _ _ e).2 hc)
    refine (member_congr _ _ e v read).trans ((read_next_family_members p X (childTable T p) e v).trans ?_)
    change (∃ b < termValue (interlacingCount p) e, ∃ x,
      WordMember e (entry (childTable T p) (num b)) x ∧
        termValue (borderFilling p (entry (interlacingWords p) (num b)) X (num x)) e = v) ↔
      (∃ b < termValue (interlacingCount p) e, ∃ x,
        PackedSourceFamily S e r (childAddress p (entry (interlacingWords p) (num b))) x ∧
          termValue (borderFilling p (entry (interlacingWords p) (num b)) X (num x)) e = v)
    apply exists_congr
    intro b
    apply and_congr_right
    intro hb
    apply exists_congr
    intro x
    apply and_congr_left
    intro _
    let w := entry (interlacingWords p) (num b)
    have childProof : ([] : List (Fm PTm k)) ⊢[PRAAx] lt (num b) (interlacingCount p) ⟶
        entry (childTable T p) (num b) ≐ familyAt S (num r) (childAddress p w) :=
      .impI (child_table_at T p (num b) Prf.hyp0)
    have childRead : termValue (entry (childTable T p) (num b)) e =
        termValue (familyAt S (num r) (childAddress p w)) e :=
      naturalTerms_sound childProof e (by simp)
        ((holds_lt _ _ e).2 (by simpa only [eval_numeral] using hb))
    have childBound : termValue (childAddress p w) e < termValue (tableSize S) e :=
      (holds_lt _ _ e).1 (naturalTerms_sound (child_address_bounded (Γ := []) S (num r) c w) e (by simp))
    exact (member_congr _ _ e x childRead).trans (ih _ _ childBound)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyTableReading
