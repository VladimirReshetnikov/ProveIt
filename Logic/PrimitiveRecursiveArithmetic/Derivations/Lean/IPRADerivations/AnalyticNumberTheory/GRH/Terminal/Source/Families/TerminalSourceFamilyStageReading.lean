import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyStage
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingReading

/-! # Read every member of a compiled source-family stage -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyStageReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue term_subst naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length flattenedLengthBody flattenedPrefix)
open TerminalBorderingFillings (borderFilling subst_borderFilling)
open TerminalInterlacingWords (interlacingCount interlacingWords)
open TerminalSourceFamilyStage (borderedBlocks nextFamily branchStart bordered_block_at
  map_border_length next_family_at next_family_length)
open StandardArithmetic (eval_add eval_sumF eval_inst2 holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open RuntimeDeterminantPermutationReading (eval_entry)

open scoped Fm BigOperators

set_option autoImplicit false
set_option maxHeartbeats 230000

variable {k : ℕ}

/-- A natural code occurs at some live index of a sequence term. -/
def WordMember (e : Fin k → ℕ) (P : PTm k) (x : ℕ) : Prop :=
  ∃ i < termValue (length P) e, termValue (entry P (num i)) e = x

private theorem read_bound {s t : PTm k} (e : Fin k → ℕ)
    (h : termValue s e < termValue t e) : LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA.naturalTerms.Holds
      (lt s t) e :=
  (holds_lt _ _ e).2 h

private theorem read_child_block_length (p X Q : PTm k) (e : Fin k → ℕ) {j : ℕ}
    (hj : j < termValue (interlacingCount p) e) :
    termValue (length (entry (borderedBlocks p X Q) (num j))) e = termValue (length (entry Q (num j))) e := by
  have proof : ([] : List (Fm PTm k)) ⊢[PRAAx] lt (num j) (interlacingCount p) ⟶
      length (entry (borderedBlocks p X Q) (num j)) ≐ length (entry Q (num j)) :=
    .impI ((congrFst (bordered_block_at p X Q (num j) Prf.hyp0)).eqTrans
      (map_border_length p (entry (interlacingWords p) (num j)) X (entry Q (num j))))
  exact naturalTerms_sound proof e (by simp) (read_bound e (by simpa only [eval_numeral] using hj))

theorem read_branch_start (p X Q j : PTm k) (e : Fin k → ℕ)
    (hj : termValue j e ≤ termValue (interlacingCount p) e) :
    termValue (branchStart p X Q j) e =
      ∑ b ∈ Finset.range (termValue j e), termValue (length (entry Q (num b))) e := by
  rw [branchStart, flattenedPrefix, eval_sumF]
  apply Finset.sum_congr rfl
  intro b hb
  have read :
      termValue flattenedLengthBody ![b, termValue (borderedBlocks p X Q) e] =
        termValue (length (entry (borderedBlocks p X Q) (num b))) e := by
    rw [← eval_numeral b e, ← eval_inst2]
    simp only [flattenedLengthBody, length, inst2, subst_fstT, subst_entry,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, eval_numeral]
  exact read.trans (read_child_block_length p X Q e ((Finset.mem_range.mp hb).trans_le hj))

/-- The computed output length is exactly the sum of the child block lengths. -/
theorem read_next_family_length (p X Q : PTm k) (e : Fin k → ℕ) :
    termValue (length (nextFamily p X Q)) e =
      ∑ b ∈ Finset.range (termValue (interlacingCount p) e), termValue (length (entry Q (num b))) e :=
  (StandardArithmetic.eval_eq e (next_family_length p X Q)).trans
    (read_branch_start p X Q (interlacingCount p) e le_rfl)

theorem border_value_congr (p w X A B : PTm k) (e : Fin k → ℕ)
    (eq : termValue A e = termValue B e) :
    termValue (borderFilling p w X A) e = termValue (borderFilling p w X B) e := by
  let F : PTm 4 := borderFilling (var 0) (var 1) (var 2) (var 3)
  have read (Z : PTm k) :
      termValue (borderFilling p w X Z) e =
        termValue F (fun j => termValue (![p, w, X, Z] j) e) := by
    rw [← term_subst]
    simp only [F, subst_borderFilling, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [read, read]
  apply congrArg (termValue F)
  funext j
  fin_cases j <;> first | rfl | exact eq

private theorem sum_prefix_mono (s : ℕ → ℕ) {m n : ℕ} (le : m ≤ n) :
    (∑ b ∈ Finset.range m, s b) ≤ ∑ b ∈ Finset.range n, s b :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono le) (fun _ _ _ => Nat.zero_le _)

private theorem locate_offset (s : ℕ → ℕ) (n t : ℕ)
    (ht : t < ∑ b ∈ Finset.range n, s b) :
    ∃ b < n, ∃ i < s b, t = (∑ a ∈ Finset.range b, s a) + i := by
  induction n with
  | zero => simp at ht
  | succ n ih =>
    by_cases old : t < ∑ b ∈ Finset.range n, s b
    · obtain ⟨b, hb, i, hi, eq⟩ := ih old
      exact ⟨b, Nat.lt_succ_of_lt hb, i, hi, eq⟩
    · rw [Finset.sum_range_succ] at ht
      refine ⟨n, Nat.lt_succ_self n, t - (∑ b ∈ Finset.range n, s b), ?_, ?_⟩ <;> omega

theorem read_next_family_at (p X Q : PTm k) (e : Fin k → ℕ) {b i : ℕ}
    (hb : b < termValue (interlacingCount p) e)
    (hi : i < termValue (length (entry Q (num b))) e) :
    termValue (entry (nextFamily p X Q)
      (num ((∑ a ∈ Finset.range b, termValue (length (entry Q (num a))) e) + i))) e =
      termValue (borderFilling p (entry (interlacingWords p) (num b)) X (entry (entry Q (num b)) (num i))) e := by
  have proof : ([] : List (Fm PTm k)) ⊢[PRAAx]
      lt (num b) (interlacingCount p) ⟶ lt (num i) (length (entry Q (num b))) ⟶
        entry (nextFamily p X Q) (branchStart p X Q (num b) + num i) ≐
          borderFilling p (entry (interlacingWords p) (num b)) X (entry (entry Q (num b)) (num i)) :=
    .impI (.impI (next_family_at p X Q (num b) (num i) Prf.hyp1 Prf.hyp0))
  have read := naturalTerms_sound proof e (by simp)
    (read_bound e (by simpa only [eval_numeral] using hb))
    (read_bound e (by simpa only [eval_numeral] using hi))
  change termValue (entry (nextFamily p X Q) (branchStart p X Q (num b) + num i)) e =
    termValue (borderFilling p (entry (interlacingWords p) (num b)) X
      (entry (entry Q (num b)) (num i))) e at read
  rw [eval_entry, eval_add, read_branch_start p X Q (num b) e (by simpa only [eval_numeral] using hb.le),
    eval_numeral, eval_numeral] at read
  simpa only [eval_entry, eval_numeral] using read

/-- Reading the complete compiled family is equivalent to choosing a
retained branch, choosing a child member, and bordering it. -/
theorem read_next_family_members (p X Q : PTm k) (e : Fin k → ℕ) (v : ℕ) :
    WordMember e (nextFamily p X Q) v ↔
      ∃ b < termValue (interlacingCount p) e, ∃ x, WordMember e (entry Q (num b)) x ∧
        termValue (borderFilling p (entry (interlacingWords p) (num b)) X (num x)) e = v := by
  let s (b : ℕ) := termValue (length (entry Q (num b))) e
  let N := termValue (interlacingCount p) e
  have L : termValue (length (nextFamily p X Q)) e = ∑ b ∈ Finset.range N, s b :=
    read_next_family_length p X Q e
  constructor
  · rintro ⟨t, ht, htval⟩
    rw [L] at ht
    obtain ⟨b, hb, i, hi, atIndex⟩ := locate_offset s N t ht
    let x := termValue (entry (entry Q (num b)) (num i)) e
    refine ⟨b, hb, x, ⟨i, hi, rfl⟩, ?_⟩
    have br := read_next_family_at p X Q e hb hi
    have eq := border_value_congr p (entry (interlacingWords p) (num b)) X
      (entry (entry Q (num b)) (num i)) (num x) e (eval_numeral x e).symm
    rw [atIndex] at htval
    exact eq.symm.trans (br.symm.trans htval)
  · rintro ⟨b, hb, x, ⟨i, hi, eq⟩, val⟩
    let t := (∑ a ∈ Finset.range b, s a) + i
    refine ⟨t, ?_, ?_⟩
    · rw [L]
      have ltSum : t < ∑ a ∈ Finset.range (b + 1), s a := by
        rw [Finset.sum_range_succ]
        exact Nat.add_lt_add_left hi _
      exact ltSum.trans_le (sum_prefix_mono s hb)
    · have br := read_next_family_at p X Q e hb hi
      apply br.trans
      refine (border_value_congr p (entry (interlacingWords p) (num b)) X
        (entry (entry Q (num b)) (num i)) (num x) e (eq.trans (eval_numeral x e).symm)).trans val

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyStageReading
