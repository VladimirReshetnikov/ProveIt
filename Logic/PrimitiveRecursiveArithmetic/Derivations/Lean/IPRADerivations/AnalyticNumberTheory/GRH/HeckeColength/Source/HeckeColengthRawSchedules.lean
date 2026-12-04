import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthRawResidueInput

/-!
# Generate the edge letter schedules from the common raw word

The source ordinals identify a raw input for each edge, letter and
matrix cell. Every generated residue vector comes from this single
native word.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRawSchedules

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic (eval_add eval_mul holds_lt eval_eq_single)
open StandardGaussianFiniteFolds (eval_numeral)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthPackedMinor (width modulus read_digit)
open HeckeColengthRawResidueInput
  (rawInputVector subst_rawInputVector rawInputDigit raw_input_vector_at)

set_option autoImplicit false
set_option maxHeartbeats 270000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def scheduleData (P W A : PTm k) : PTm k := pairT (pairT P W) A

ipra_subst scheduleData [subst_pairT]

private def matrixBody : PTm 3 :=
  rawInputVector (fstT (fstT (var 2))) (sndT (fstT (var 2))) (cell (sndT (var 2)) (var 0) (var 1))

/-- The raw matrix at a fixed edge and letter, from its actual ordinal
table in the original row and column order. -/
def rawInputMatrix (P W d A : PTm k) : PTm k := table matrixBody d d (scheduleData P W A)

ipra_subst rawInputMatrix [subst_table, subst_scheduleData]

theorem raw_input_matrix_at (P W d A i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (rawInputMatrix P W d A) i j ≐ rawInputVector P W (cell A i j) := by
  refine (table_lookup matrixBody d d (scheduleData P W A) i j hi hj).eqTrans ?_
  simp only [matrixBody, scheduleData, subst_rawInputVector, subst_cell, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have pw := fst_pair (Γ := Γ) (pairT P W) A
  ipra_congr (rawInputVector (var 0) (var 1) (cell (var 2) (var 3) (var 4)) : PTm 5)
    with [(congrFst pw).eqTrans (fst_pair P W), (congrSnd pw).eqTrans (snd_pair P W),
      snd_pair (pairT P W) A, .eqRefl i, .eqRefl j]

private def matrixScheduleBody : PTm 2 :=
  rawInputMatrix (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (sndT (var 1)))
    (entry (sndT (sndT (var 1))) (var 0))

/-- Decode all original letter matrices belonging to one edge. -/
def rawInputLetters (P W L d A : PTm k) : PTm k :=
  sequence matrixScheduleBody L (scheduleData P W (pairT d A))

ipra_subst rawInputLetters [subst_sequence, subst_scheduleData, subst_pairT]

theorem raw_input_letters_at (P W L d A s : PTm k) (hs : Γ ⊢[PRAAx] lt s L) :
    Γ ⊢[PRAAx] entry (rawInputLetters P W L d A) s ≐ rawInputMatrix P W d (entry A s) := by
  refine (sequence_decode matrixScheduleBody hs).eqTrans ?_
  simp only [matrixScheduleBody, scheduleData, inst2, subst_rawInputMatrix, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have pw := fst_pair (Γ := Γ) (pairT P W) (pairT d A)
  have da := snd_pair (Γ := Γ) (pairT P W) (pairT d A)
  ipra_congr (rawInputMatrix (var 0) (var 1) (var 2) (entry (var 3) (var 4)) : PTm 5)
    with [(congrFst pw).eqTrans (fst_pair P W), (congrSnd pw).eqTrans (snd_pair P W),
      (congrFst da).eqTrans (fst_pair d A), (congrSnd da).eqTrans (snd_pair d A), .eqRefl s]

private def edgeScheduleBody : PTm 2 :=
  rawInputLetters (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (entry (sndT (sndT (sndT (var 1)))) (var 0))

/-- Decode the per-edge raw letter input used by the compiled slices.
The outer input table lists one original ordinal schedule per edge. -/
def rawInputEdgeLetters (P W E L d A : PTm k) : PTm k :=
  sequence edgeScheduleBody E (scheduleData P W (pairT L (pairT d A)))

ipra_subst rawInputEdgeLetters [subst_sequence, subst_scheduleData, subst_pairT]

theorem raw_input_edge_letters_at (P W E L d A b : PTm k) (hb : Γ ⊢[PRAAx] lt b E) :
    Γ ⊢[PRAAx] entry (rawInputEdgeLetters P W E L d A) b ≐ rawInputLetters P W L d (entry A b) := by
  refine (sequence_decode edgeScheduleBody hb).eqTrans ?_
  simp only [edgeScheduleBody, scheduleData, inst2, subst_rawInputLetters, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have pw := fst_pair (Γ := Γ) (pairT P W) (pairT L (pairT d A))
  have lda := snd_pair (Γ := Γ) (pairT P W) (pairT L (pairT d A))
  have da := (congrSnd lda).eqTrans (snd_pair L (pairT d A))
  ipra_congr (rawInputLetters (var 0) (var 1) (var 2) (var 3) (entry (var 4) (var 5)) : PTm 6)
    with [(congrFst pw).eqTrans (fst_pair P W), (congrSnd pw).eqTrans (snd_pair P W),
      (congrFst lda).eqTrans (fst_pair L (pairT d A)), (congrFst da).eqTrans (fst_pair d A),
      (congrSnd da).eqTrans (snd_pair d A), .eqRefl b]

/-- All live raw coordinates read the corresponding address of the
common native coefficient word. -/
theorem raw_edge_letter_coordinate_at (P W E L d A b s i j l : PTm k)
    (hb : Γ ⊢[PRAAx] lt b E) (hs : Γ ⊢[PRAAx] lt s L)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (cell (entry (entry (rawInputEdgeLetters P W E L d A) b) s) i j) l ≐
      rawInputDigit P W (cell (entry (entry A b) s) i j) l := by
  have hLetters := raw_input_edge_letters_at P W E L d A b hb
  have hMatrix := (entry_congr hLetters (.eqRefl s)).eqTrans
    (raw_input_letters_at P W L d (entry A b) s hs)
  have hVector : Γ ⊢[PRAAx] cell (entry (entry (rawInputEdgeLetters P W E L d A) b) s) i j ≐
      rawInputVector P W (cell (entry (entry A b) s) i j) :=
    (entry_congr (entry_congr hMatrix (.eqRefl i)) (.eqRefl j)).eqTrans
      (raw_input_matrix_at P W d (entry (entry A b) s) i j hi hj)
  exact (entry_congr hVector (.eqRefl l)).eqTrans
    (raw_input_vector_at P W (cell (entry (entry A b) s) i j) l hl)

/-- The full raw letter lookup reaches the exact native digit in the standard model. -/
theorem read_raw_edge_letter_coordinate (P W E L d A : PTm k) (e : Fin k → ℕ)
    (hq : 0 < termValue (modulus P) e) (b : Fin (termValue E e)) (s : Fin (termValue L e))
    (i j : Fin (termValue d e)) (l : Fin (termValue (width P) e)) :
    let ordinal := cell (entry (entry A (num b.val)) (num s.val)) (num i.val) (num j.val)
    termValue (entry (cell (entry (entry (rawInputEdgeLetters P W E L d A) (num b.val))
      (num s.val)) (num i.val) (num j.val)) (num l.val)) e =
      (termValue W e / (termValue (modulus P) e)^
        (l.val + termValue (width P) e*termValue ordinal e)) % termValue (modulus P) e := by
  let Δ := [lt (num l.val) (width P), lt (num j.val) d, lt (num i.val) d,
    lt (num s.val) L, lt (num b.val) E]
  have hb := (holds_lt (num b.val) E e).2 (by simpa only [eval_numeral] using b.isLt)
  have hs := (holds_lt (num s.val) L e).2 (by simpa only [eval_numeral] using s.isLt)
  have hi := (holds_lt (num i.val) d e).2 (by simpa only [eval_numeral] using i.isLt)
  have hj := (holds_lt (num j.val) d e).2 (by simpa only [eval_numeral] using j.isLt)
  have hl := (holds_lt (num l.val) (width P) e).2 (by simpa only [eval_numeral] using l.isLt)
  have proof := raw_edge_letter_coordinate_at (Γ := Δ) P W E L d A
    (num b.val) (num s.val) (num i.val) (num j.val) (num l.val)
    Prf.hyp0.wk.wk.wk.wk Prf.hyp0.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0
  have eq : termValue (entry (cell (entry (entry (rawInputEdgeLetters P W E L d A) (num b.val))
      (num s.val)) (num i.val) (num j.val)) (num l.val)) e =
      termValue (rawInputDigit P W (cell (entry (entry A (num b.val)) (num s.val)) (num i.val)
        (num j.val)) (num l.val)) e :=
    naturalTerms_sound proof e (by simp [Δ, hb, hs, hi, hj, hl])
  dsimp only
  rw [eq, rawInputDigit, read_digit _ _ _ e hq, eval_add, eval_mul, eval_numeral]

private def transitionBody : PTm 2 :=
  rawInputVector (fstT (fstT (var 1))) (sndT (fstT (var 1))) (entry (sndT (var 1)) (var 0))

/-- Decode the original transition vectors for the same edges from
their literal raw addresses in the same residue word. -/
def rawInputTransitions (P W E A : PTm k) : PTm k :=
  sequence transitionBody E (scheduleData P W A)

ipra_subst rawInputTransitions [subst_sequence, subst_scheduleData]

theorem raw_input_transition_at (P W E A b : PTm k) (hb : Γ ⊢[PRAAx] lt b E) :
    Γ ⊢[PRAAx] entry (rawInputTransitions P W E A) b ≐ rawInputVector P W (entry A b) := by
  refine (sequence_decode transitionBody hb).eqTrans ?_
  simp only [transitionBody, scheduleData, inst2, subst_rawInputVector, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have pw := fst_pair (Γ := Γ) (pairT P W) A
  ipra_congr (rawInputVector (var 0) (var 1) (entry (var 2) (var 3)) : PTm 4)
    with [(congrFst pw).eqTrans (fst_pair P W), (congrSnd pw).eqTrans (snd_pair P W),
      snd_pair (pairT P W) A, .eqRefl b]

/-- A live transition coordinate reads its exact address in the
common native word. -/
theorem raw_transition_coordinate_at (P W E A b l : PTm k)
    (hb : Γ ⊢[PRAAx] lt b E) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (entry (rawInputTransitions P W E A) b) l ≐ rawInputDigit P W (entry A b) l :=
  (entry_congr (raw_input_transition_at P W E A b hb) (.eqRefl l)).eqTrans
    (raw_input_vector_at P W (entry A b) l hl)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRawSchedules
