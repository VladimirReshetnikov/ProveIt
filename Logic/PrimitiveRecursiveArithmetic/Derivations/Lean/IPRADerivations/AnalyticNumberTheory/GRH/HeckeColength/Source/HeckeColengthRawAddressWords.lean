import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthRawSchedules

/-!
# Arithmetic addresses of the three raw source blocks

The raw source word lists the origin basis changes, terminus basis
changes, and transition matrices in consecutive blocks. The index
within each block has the column varying fastest.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRawAddressWords

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open StandardArithmetic (eval_add eval_mul eval_eq_single holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)


set_option autoImplicit false
set_option maxHeartbeats 330000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def progressionBody : PTm 2 :=
  fstT (var 1) + sndT (var 1) * var 0

private def progression (N offset step : PTm k) : PTm k :=
  sequence progressionBody N (pairT offset step)

ipra_subst progression [subst_sequence, subst_pairT]

private theorem progression_at (N offset step b : PTm k) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] entry (progression N offset step) b ≐ offset + step*b := by
  refine (sequence_decode progressionBody hb).eqTrans ?_
  simp only [progressionBody, inst2, PTm.subst_add, PTm.subst_mul, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAdd (fst_pair offset step) (congrMul (snd_pair offset step) (.eqRefl b))

private def matrixAddress (d offset i j : PTm k) : PTm k := offset + d*i + j

ipra_subst matrixAddress [PTm.subst_add, PTm.subst_mul]

private def matrixBody : PTm 3 :=
  matrixAddress (fstT (var 2)) (sndT (var 2)) (var 0) (var 1)

private def matrixAddresses (d offset : PTm k) : PTm k :=
  table matrixBody d d (pairT d offset)

ipra_subst matrixAddresses [subst_table, subst_pairT]

private theorem matrix_address_at (d offset i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (matrixAddresses d offset) i j ≐ matrixAddress d offset i j := by
  refine (table_lookup matrixBody d d (pairT d offset) i j hi hj).eqTrans ?_
  simp only [matrixBody, subst_matrixAddress, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ipra_congr (matrixAddress (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair d offset, snd_pair d offset, .eqRefl i, .eqRefl j]

private def letterOffset (d offset s : PTm k) : PTm k :=
  offset + (d*d)*s

ipra_subst letterOffset [PTm.subst_add, PTm.subst_mul]

private def letterBody : PTm 2 :=
  matrixAddresses (fstT (var 1)) (letterOffset (fstT (var 1)) (sndT (var 1)) (var 0))

private def letterAddresses (L d offset : PTm k) : PTm k :=
  sequence letterBody L (pairT d offset)

ipra_subst letterAddresses [subst_sequence, subst_pairT]

private theorem letter_addresses_at (L d offset s : PTm k) (hs : Γ ⊢[PRAAx] lt s L) :
    Γ ⊢[PRAAx] entry (letterAddresses L d offset) s ≐
      matrixAddresses d (letterOffset d offset s) := by
  refine (sequence_decode letterBody hs).eqTrans ?_
  simp only [letterBody, inst2, subst_matrixAddresses, subst_letterOffset, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (matrixAddresses (var 0) (letterOffset (var 0) (var 1) (var 2)) : PTm 3)
    with [fst_pair d offset, snd_pair d offset, .eqRefl s]

private def edgeOffset (L d offset b : PTm k) : PTm k :=
  offset + ((d*d)*L)*b

ipra_subst edgeOffset [PTm.subst_add, PTm.subst_mul]

private def edgeBody : PTm 2 :=
  letterAddresses (fstT (var 1)) (fstT (sndT (var 1)))
    (edgeOffset (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0))

/-- Arithmetic letter addresses for every edge, in edge, letter, row,
and column order. The offset selects the source or terminus block. -/
def edgeLetterAddresses (E L d offset : PTm k) : PTm k :=
  sequence edgeBody E (pairT L (pairT d offset))

ipra_subst edgeLetterAddresses [subst_sequence, subst_pairT]

private theorem edge_addresses_at (E L d offset b : PTm k) (hb : Γ ⊢[PRAAx] lt b E) :
    Γ ⊢[PRAAx] entry (edgeLetterAddresses E L d offset) b ≐
      letterAddresses L d (edgeOffset L d offset b) := by
  refine (sequence_decode edgeBody hb).eqTrans ?_
  simp only [edgeBody, inst2, subst_letterAddresses, subst_edgeOffset, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have doff := snd_pair (Γ := Γ) L (pairT d offset)
  ipra_congr (letterAddresses (var 0) (var 1) (edgeOffset (var 0) (var 1) (var 2) (var 3)) : PTm 4)
    with [fst_pair L (pairT d offset), (congrFst doff).eqTrans (fst_pair d offset),
      (congrSnd doff).eqTrans (snd_pair d offset), .eqRefl b]

/-- All live arithmetic letter addresses are the literal offset plus
a row-major position in the original edge-major letter data. -/
theorem edge_letter_address_at (E L d offset b s i j : PTm k)
    (hb : Γ ⊢[PRAAx] lt b E) (hs : Γ ⊢[PRAAx] lt s L)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (entry (entry (edgeLetterAddresses E L d offset) b) s) i j ≐
      offset + ((d*d)*L)*b + (d*d)*s + d*i + j := by
  have hLetter := (entry_congr (edge_addresses_at E L d offset b hb) (.eqRefl s)).eqTrans
    (letter_addresses_at L d (edgeOffset L d offset b) s hs)
  exact (entry_congr (entry_congr hLetter (.eqRefl i)) (.eqRefl j)).eqTrans
    (matrix_address_at d (letterOffset d (edgeOffset L d offset b) s) i j hi hj)

/-- The one transition entry per edge, at fixed row and column in the
original transition block. -/
def edgeTransitionAddresses (E d offset i j : PTm k) : PTm k :=
  progression E (matrixAddress d offset i j) (d*d)

ipra_subst edgeTransitionAddresses [subst_progression, subst_matrixAddress, PTm.subst_mul]

theorem edge_transition_address_at (E d offset b i j : PTm k)
    (hb : Γ ⊢[PRAAx] lt b E) :
    Γ ⊢[PRAAx] entry (edgeTransitionAddresses E d offset i j) b ≐
      offset + d*i + j + (d*d)*b :=
  progression_at E (matrixAddress d offset i j) (d*d) b hb

/-- The natural value is the corresponding mixed-radix letter
address. -/
theorem read_edge_letter_address (E L d offset : PTm k) (e : Fin k → ℕ)
    (b : Fin (termValue E e)) (s : Fin (termValue L e)) (i j : Fin (termValue d e)) :
    termValue (cell (entry (entry (edgeLetterAddresses E L d offset) (num b.val))
      (num s.val)) (num i.val) (num j.val)) e =
      termValue offset e + j.val + termValue d e * (i.val + termValue d e *
        (s.val + termValue L e * b.val)) := by
  let Δ := [lt (num j.val) d, lt (num i.val) d, lt (num s.val) L, lt (num b.val) E]
  have hb := (holds_lt (num b.val) E e).2 (by simpa only [eval_numeral] using b.isLt)
  have hs := (holds_lt (num s.val) L e).2 (by simpa only [eval_numeral] using s.isLt)
  have hi := (holds_lt (num i.val) d e).2 (by simpa only [eval_numeral] using i.isLt)
  have hj := (holds_lt (num j.val) d e).2 (by simpa only [eval_numeral] using j.isLt)
  have proof := edge_letter_address_at (Γ := Δ) E L d offset (num b.val) (num s.val) (num i.val)
    (num j.val) Prf.hyp0.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0
  have valueEq : termValue (cell (entry (entry (edgeLetterAddresses E L d offset)
      (num b.val)) (num s.val)) (num i.val) (num j.val)) e =
        termValue (offset + ((d*d)*L)*(num b.val) + (d*d)*(num s.val) + d*(num i.val) + num j.val) e :=
    naturalTerms_sound proof e (by simp [Δ, hb, hs, hi, hj])
  rw [valueEq]
  simp only [eval_add, eval_mul, eval_numeral]
  ring

theorem read_edge_transition_address (E d offset i j : PTm k) (e : Fin k → ℕ)
    (b : Fin (termValue E e)) :
    termValue (entry (edgeTransitionAddresses E d offset i j) (num b.val)) e =
      termValue offset e + termValue j e + termValue d e * (termValue i e + termValue d e * b.val) := by
  have hb := (holds_lt (num b.val) E e).2 (by simpa only [eval_numeral] using b.isLt)
  rw [eval_eq_single e hb (edge_transition_address_at E d offset (num b.val) i j Prf.hyp0)]
  simp only [eval_add, eval_mul, eval_numeral]
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRawAddressWords
