import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.AggregateReading
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.PolyStep
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardEuclideanReading
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.RuntimeDeterminantPermutationReading
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianRationalFiberVandermonde

/-!
# The selected augmented Hecke matrix from its packed residue entries

The matrix word stores one integral basis vector per entry, with the
basis coordinate varying fastest and the matrix in row-major order.
A selector digit names a column in the original matrix followed by
the scalar identity columns. The result is a square table of actual
residue vectors suitable for finite-algebra determinant evaluation.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPackedMinor

open_ipra exports
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg sg_zero sg_succ)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_entry subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open StandardArithmetic (eval_add eval_mul eval_monus eval_quo eval_rem eval_pw holds_lt holds_le eval_eq_single)
open StandardEuclideanReading (eval_eqb)

set_option autoImplicit false
set_option maxHeartbeats 200000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Input words share a residue modulus and an integral basis. -/
def residuePacket (q d m A U : PTm k) : PTm k := pairT (pairT q d) (pairT m (pairT A U))

abbrev modulus (P : PTm k) : PTm k := fstT (fstT P)
abbrev width (P : PTm k) : PTm k := sndT (fstT P)
abbrev order (P : PTm k) : PTm k := fstT (sndT P)
abbrev matrixWord (P : PTm k) : PTm k := fstT (sndT (sndT P))
abbrev unitWord (P : PTm k) : PTm k := sndT (sndT (sndT P))

ipra_subst residuePacket [subst_pairT]

/-- Read basis coordinate `l` at an original edge matrix entry. -/
def originalCoordinate (P i c l : PTm k) : PTm k :=
  digit (modulus P) (matrixWord P) (l + width P * (c + order P * i))

/-- Read the coordinate at the appended scalar identity column.
The scalar input is the literal source modulus `p^j`. -/
def identityCoordinate (P v i c l : PTm k) : PTm k :=
  rem (eqb i (monus c (order P)) * v * digit (modulus P) (unitWord P) l) (modulus P)

/-- Read the coordinate on the original or appended side according to
the literal column label. -/
def augmentedCoordinate (P v i c l : PTm k) : PTm k :=
  sg (monus (order P) c) * originalCoordinate P i c l +
    monus one (monus (order P) c) * identityCoordinate P v i c l

ipra_subst originalCoordinate [subst_digit, subst_fstT, subst_sndT]
ipra_subst identityCoordinate [subst_digit, subst_fstT, subst_sndT]
ipra_subst augmentedCoordinate [subst_originalCoordinate, subst_identityCoordinate, subst_fstT, subst_sndT]

theorem augmented_coordinate_original (P v i c l : PTm k)
    (hc : Γ ⊢[PRAAx] lt c (order P)) :
    Γ ⊢[PRAAx] augmentedCoordinate P v i c l ≐ originalCoordinate P i c l := by
  have h := Common.monus_succ_of_lt hc
  exact weighted_select_left ((Common.congrSg h).eqTrans (sg_succ _))
    ((congrMonus (.eqRefl _) h).eqTrans ((succ_monus_succ _ _).eqTrans (zero_monus _)))

theorem augmented_coordinate_identity (P v i c l : PTm k)
    (hc : Γ ⊢[PRAAx] le (order P) c) :
    Γ ⊢[PRAAx] augmentedCoordinate P v i c l ≐ identityCoordinate P v i c l :=
  weighted_select_right ((Common.congrSg hc).eqTrans sg_zero)
    ((congrMonus (.eqRefl _) hc).eqTrans (monus_zero _))

/-- A column label in the selector word has radix twice the source
matrix order, covering both blocks of the augmented matrix. -/
def selectedColumn (P W j : PTm k) : PTm k := digit (order P + order P) W j

ipra_subst selectedColumn [subst_digit, subst_fstT, subst_sndT]

private def vectorData (P v i c : PTm k) : PTm k := pairT (pairT P v) (pairT i c)

ipra_subst vectorData [subst_pairT]

private def vectorBody : PTm 2 :=
  augmentedCoordinate (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- The complete residue vector at one selected edge or identity cell. -/
def augmentedCell (P v i c : PTm k) : PTm k :=
  sequence vectorBody (width P) (vectorData P v i c)

ipra_subst augmentedCell [subst_sequence, subst_vectorData, subst_fstT, subst_sndT]

theorem augmented_cell_at (P v i c l : PTm k) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (augmentedCell P v i c) l ≐ augmentedCoordinate P v i c l := by
  refine (sequence_decode vectorBody hl).eqTrans ?_
  simp only [vectorBody, vectorData, inst2, subst_augmentedCoordinate, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have pv := fst_pair (Γ := Γ) (pairT P v) (pairT i c)
  have ic := snd_pair (Γ := Γ) (pairT P v) (pairT i c)
  ipra_congr (augmentedCoordinate (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst pv).eqTrans (fst_pair P v), (congrSnd pv).eqTrans (snd_pair P v),
      (congrFst ic).eqTrans (fst_pair i c), (congrSnd ic).eqTrans (snd_pair i c), .eqRefl l]

private def matrixData (P v W : PTm k) : PTm k := pairT (pairT P v) W

ipra_subst matrixData [subst_pairT]

private def minorBody : PTm 3 :=
  augmentedCell (fstT (fstT (var 2))) (sndT (fstT (var 2))) (var 0)
    (selectedColumn (fstT (fstT (var 2))) (sndT (var 2)) (var 1))

/-- The actual selected augmented matrix as a square finite table of
residue vectors. -/
def selectedMinor (P v W : PTm k) : PTm k :=
  table minorBody (order P) (order P) (matrixData P v W)

ipra_subst selectedMinor [subst_table, subst_matrixData, subst_fstT, subst_sndT]

theorem selected_minor_cell_at (P v W i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i (order P)) (hj : Γ ⊢[PRAAx] lt j (order P)) :
    Γ ⊢[PRAAx] cell (selectedMinor P v W) i j ≐ augmentedCell P v i (selectedColumn P W j) := by
  refine (table_lookup minorBody _ _ _ i j hi hj).eqTrans ?_
  simp only [minorBody, matrixData, subst_augmentedCell, subst_selectedColumn, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have pv := fst_pair (Γ := Γ) (pairT P v) W
  ipra_congr (augmentedCell (var 0) (var 1) (var 2) (selectedColumn (var 0) (var 3) (var 4)) : PTm 5)
    with [(congrFst pv).eqTrans (fst_pair P v), (congrSnd pv).eqTrans (snd_pair P v), .eqRefl i,
      snd_pair (pairT P v) W, .eqRefl j]

/-- The open coordinate query reads the same source column, including
the scalar identity columns in the augmented block. -/
theorem selected_minor_coordinate_at (P v W i j l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i (order P)) (hj : Γ ⊢[PRAAx] lt j (order P))
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (cell (selectedMinor P v W) i j) l ≐
      augmentedCoordinate P v i (selectedColumn P W j) l :=
  (LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr
    (selected_minor_cell_at P v W i j hi hj) (.eqRefl l)).eqTrans
      (augmented_cell_at P v i (selectedColumn P W j) l hl)

theorem read_digit (q W i : PTm k) (e : Fin k → ℕ) (hq : 0 < termValue q e) :
    termValue (digit q W i) e = (termValue W e / (termValue q e)^(termValue i e)) % termValue q e := by
  rw [digit, eval_rem _ _ _ hq, eval_quo _ _ _ (by rw [eval_pw]; exact Nat.pow_pos hq), eval_pw]

/-- The actual residue entry reads the same packed native coordinate. -/
theorem read_augmented_coordinate (P v i c l : PTm k) (e : Fin k → ℕ)
    (hq : 0 < termValue (modulus P) e) :
    termValue (augmentedCoordinate P v i c l) e =
      if termValue c e < termValue (order P) e then
        (termValue (matrixWord P) e /
          (termValue (modulus P) e)^(termValue l e + termValue (width P) e *
            (termValue c e + termValue (order P) e * termValue i e))) % termValue (modulus P) e
      else if termValue i e = termValue c e - termValue (order P) e then
        (termValue v e * ((termValue (unitWord P) e /
          (termValue (modulus P) e)^termValue l e) % termValue (modulus P) e)) % termValue (modulus P) e
      else 0 := by
  by_cases h : termValue c e < termValue (order P) e
  · rw [if_pos h, eval_eq_single e ((holds_lt c (order P) e).2 h)
      (augmented_coordinate_original P v i c l Prf.hyp0), originalCoordinate, read_digit _ _ _ e hq]
    simp only [eval_add, eval_mul]
  · rw [if_neg h, eval_eq_single e ((holds_le (order P) c e).2 (Nat.le_of_not_gt h))
      (augmented_coordinate_identity P v i c l Prf.hyp0), identityCoordinate, eval_rem _ _ _ hq]
    simp only [eval_mul, StandardEuclideanReading.eval_eqb, eval_monus, read_digit _ _ _ e hq]
    split_ifs <;> simp

theorem selected_column_lt (P W j : PTm k)
    (hm : Γ ⊢[PRAAx] le one (order P + order P)) :
    Γ ⊢[PRAAx] lt (selectedColumn P W j) (order P + order P) :=
  LeanProofs.IPRA.AnalyticNumberTheory.GRH.rem_lt _ _ hm

/-- Standard-model readback for the same object table that is passed to
the modular determinant program. -/
theorem read_selected_minor_coordinate (P v W i j l : PTm k) (e : Fin k → ℕ)
    (hq : 0 < termValue (modulus P) e)
    (hi : termValue i e < termValue (order P) e)
    (hj : termValue j e < termValue (order P) e)
    (hl : termValue l e < termValue (width P) e) :
    let m := termValue (order P) e
    let d := termValue (width P) e
    let q := termValue (modulus P) e
    let c := (termValue W e / (m + m)^termValue j e) % (m + m)
    termValue (entry (cell (selectedMinor P v W) i j) l) e =
      if c < m then
        (termValue (matrixWord P) e / q^(termValue l e + d*(c + m*termValue i e))) % q
      else if termValue i e = c - m then
        (termValue v e * ((termValue (unitWord P) e / q^termValue l e) % q)) % q
      else 0 := by
  let Δ := [lt l (width P), lt j (order P), lt i (order P)]
  have proof := selected_minor_coordinate_at (Γ := Δ) P v W i j l Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0
  have hs₁ := (holds_lt i (order P) e).2 hi
  have hs₂ := (holds_lt j (order P) e).2 hj
  have hs₃ := (holds_lt l (width P) e).2 hl
  have h := naturalTerms_sound proof e (by simp [Δ, hs₁, hs₂, hs₃])
  change termValue (entry (cell (selectedMinor P v W) i j) l) e =
    termValue (augmentedCoordinate P v i (selectedColumn P W j) l) e at h
  have hOrder : 0 < termValue (order P + order P) e := by rw [eval_add]; omega
  dsimp only
  rw [h, read_augmented_coordinate _ _ _ _ _ e hq, selectedColumn, read_digit _ _ _ e hOrder]
  simp only [eval_add]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPackedMinor
