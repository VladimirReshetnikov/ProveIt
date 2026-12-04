import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingMarkedPairedRows
import IPRADerivations.Foundations.LeastBoundedWitness

/-!
# Primitive-recursive markings of raw source table words

Read the source words in the emitted table order. For each live row,
bounded search finds an ordinal in the original column's fibre whose
global row is the one stored in the raw word.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawFibreMarking

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.LeastBoundedWitness (ExW lt_of_exists)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open LeanProofs.IPRA.Search (mu)
open TerminalFillingProductAction (height dimension subst_height subst_dimension)
open TerminalFillingMarkedPairedRows (markedSourceRows marked_source_rows_at selected_source_row_at)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 320000

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def fibreMatchBody : PTm 2 :=
  monus one (eqb (entry (fstT (var 1)) (var 0)) (sndT (var 1)))

/-- The original fibre has some local ordinal below its dimension
whose global row is the requested one. -/
def fibreRepresentative (U d a : PTm n) : Fm PTm n :=
  ExW fibreMatchBody d (pairT U a)

/-- Find the first such local ordinal by bounded search. -/
def fibreOrdinal (U d a : PTm n) : PTm n :=
  mu fibreMatchBody d (pairT U a)

ipra_subst fibreRepresentative [ExW, subst_lt, subst_inst2, subst_pairT, subst_up_shift']
ipra_subst fibreOrdinal [subst_ap2, subst_pairT]

private theorem fibre_match_at (U a q : PTm n) :
    Γ ⊢[PRAAx] inst2 fibreMatchBody q (pairT U a) ≐ monus one (eqb (entry U q) a) := by
  simp only [fibreMatchBody, inst2, PTm.subst_monus, subst_eqb, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  ipra_congr (monus one (eqb (entry (var 0) (var 2)) (var 1)) : PTm 3)
    with [fst_pair U a, snd_pair U a, .eqRefl q]

/-- A known representative supplies the search premise. -/
theorem fibre_representative_of_entry (U d a q : PTm n)
    (hq : Γ ⊢[PRAAx] lt q d) (same : Γ ⊢[PRAAx] entry U q ≐ a) :
    Γ ⊢[PRAAx] fibreRepresentative U d a := by
  unfold fibreRepresentative ExW
  refine .exI q ?_
  ipra_ind_simp [subst_lt, subst_inst2, subst_pairT, Syn.subst_inst_shift]
  exact hq.andI ((fibre_match_at U a q).eqTrans (Common.eqb_compl_zero_of_eq same))

/-- A successful lookup is live and reads the requested global row. -/
theorem fibre_ordinal_spec (U d a : PTm n) (rep : Γ ⊢[PRAAx] fibreRepresentative U d a) :
    Γ ⊢[PRAAx] lt (fibreOrdinal U d a) d ⋏ (entry U (fibreOrdinal U d a) ≐ a) := by
  have found := lt_of_exists (show Γ ⊢[PRAAx] ExW fibreMatchBody d (pairT U a) from rep)
  exact found.andE₁.andI (Common.eq_of_eqb_compl_zero
    ((fibre_match_at U a (fibreOrdinal U d a)).eqSymm.eqTrans found.andE₂))

private def columnSelectorBody : PTm 2 :=
  let z := var 1
  fibreOrdinal (fstT z) (fstT (sndT z)) (entry (sndT (sndT z)) (var 0))

/-- The local fibre selectors for all live positions of a raw column. -/
def fibreColumnMarking (U R d h : PTm n) : PTm n :=
  sequence columnSelectorBody h (pairT U (pairT d R))

ipra_subst fibreColumnMarking [subst_sequence, subst_pairT]

theorem fibre_column_marking_at (U R d h a : PTm n) (ha : Γ ⊢[PRAAx] lt a h) :
    Γ ⊢[PRAAx] entry (fibreColumnMarking U R d h) a ≐ fibreOrdinal U d (entry R a) := by
  refine (sequence_decode columnSelectorBody ha).eqTrans ?_
  simp only [columnSelectorBody, inst2, subst_fibreOrdinal, subst_fstT, subst_sndT, subst_entry,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) U (pairT d R)
  ipra_congr (fibreOrdinal (var 0) (var 1) (entry (var 2) (var 3)) : PTm 4)
    with [fst_pair _ _, tail.fstE, tail.sndE, .eqRefl a]

private def wordSelectorBody : PTm 2 :=
  let z := var 1
  let j := var 0
  let A := entry (fstT z) j
  fibreColumnMarking (entry (fstT (sndT z)) j) (entry (sndT (sndT z)) j) (dimension A) (height A)

/-- Encode the selectors of one emitted word in the original diagram order. -/
def rawWordMarking (D U R d : PTm n) : PTm n :=
  sequence wordSelectorBody d (pairT D (pairT U R))

ipra_subst rawWordMarking [subst_sequence, subst_pairT]

theorem raw_word_marking_at (D U R d j : PTm n) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry (rawWordMarking D U R d) j ≐ fibreColumnMarking (entry U j) (entry R j)
      (dimension (entry D j)) (height (entry D j)) := by
  refine (sequence_decode wordSelectorBody hj).eqTrans ?_
  simp only [wordSelectorBody, inst2, subst_fibreColumnMarking, subst_fstT, subst_sndT, subst_entry,
    subst_dimension, subst_height, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) D (pairT U R)
  ipra_congr (fibreColumnMarking (entry (var 1) (var 3)) (entry (var 2) (var 3))
    (dimension (entry (var 0) (var 3))) (height (entry (var 0) (var 3))) : PTm 4)
    with [fst_pair _ _, tail.fstE, tail.sndE, .eqRefl j]

private def tableSelectorBody : PTm 2 :=
  let z := var 1
  rawWordMarking (fstT z) (fstT (sndT z)) (entry (fstT (sndT (sndT z))) (var 0)) (sndT (sndT (sndT z)))

/-- Mark every word in the raw source table in its original index order. -/
def rawFibreMarking (D U F d : PTm n) : PTm n :=
  sequence tableSelectorBody (length F) (pairT D (pairT U (pairT F d)))

ipra_subst rawFibreMarking [subst_sequence, subst_length, subst_pairT]

theorem raw_fibre_marking_length (D U F d : PTm n) : Γ ⊢[PRAAx] length (rawFibreMarking D U F d) ≐ length F :=
  sequence_length _ _ _

theorem raw_fibre_marking_at (D U F d i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length F)) :
    Γ ⊢[PRAAx] entry (rawFibreMarking D U F d) i ≐ rawWordMarking D U (entry F i) d := by
  refine (sequence_decode tableSelectorBody hi).eqTrans ?_
  simp only [tableSelectorBody, inst2, subst_rawWordMarking, subst_fstT, subst_sndT, subst_entry,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) D (pairT U (pairT F d))
  ipra_congr (rawWordMarking (var 0) (var 1) (entry (var 2) (var 4)) (var 3) : PTm 5)
    with [fst_pair _ _, tail.fstE, tail.sndE.fstE, tail.sndE.sndE, .eqRefl i]

/-- At a live raw slot having a fibre representative, the actual
marking stores a valid local selector and that selector reads exactly
the original emitted global ordinal. -/
theorem raw_fibre_marking_slot (D U F d i j a : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (length F)) (hj : Γ ⊢[PRAAx] lt j d)
    (ha : Γ ⊢[PRAAx] lt a (height (entry D j)))
    (rep : Γ ⊢[PRAAx] fibreRepresentative (entry U j) (dimension (entry D j)) (entry (entry (entry F i) j) a)) :
    let s := entry (entry (entry (rawFibreMarking D U F d) i) j) a
    Γ ⊢[PRAAx] lt s (dimension (entry D j)) ⋏ (entry (entry U j) s ≐ entry (entry (entry F i) j) a) := by
  intro s
  have word := raw_fibre_marking_at D U F d i hi
  have col := (entry_congr word (.eqRefl j)).eqTrans (raw_word_marking_at D U (entry F i) d j hj)
  have slot := (entry_congr col (.eqRefl a)).eqTrans (fibre_column_marking_at _ _ _ _ a ha)
  have found := fibre_ordinal_spec _ _ _ rep
  exact (lt_congr slot.eqSymm (.eqRefl _) found.andE₁).andI
    ((entry_congr (.eqRefl _) slot).eqTrans found.andE₂)

/-- Reading the global marked rows through their original fibre maps
returns the raw row at the same live table index. -/
theorem raw_fibre_marked_global_row (D U F d i j a : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (length F)) (hj : Γ ⊢[PRAAx] lt j d)
    (ha : Γ ⊢[PRAAx] lt a (height (entry D j)))
    (rep : Γ ⊢[PRAAx] fibreRepresentative (entry U j) (dimension (entry D j)) (entry (entry (entry F i) j) a)) :
    Γ ⊢[PRAAx] entry (entry (markedSourceRows D (rawFibreMarking D U F d) U d i) j) a ≐
      entry (entry (entry F i) j) a := by
  let P := rawFibreMarking D U F d
  have shape := marked_source_rows_at D P U d i j hj
  have decode := selected_source_row_at (entry U j) (entry (entry P i) j) (height (entry D j)) a ha
  exact (entry_congr shape (.eqRefl a)).eqTrans (decode.eqTrans (raw_fibre_marking_slot D U F d i j a hi hj ha rep).andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawFibreMarking
