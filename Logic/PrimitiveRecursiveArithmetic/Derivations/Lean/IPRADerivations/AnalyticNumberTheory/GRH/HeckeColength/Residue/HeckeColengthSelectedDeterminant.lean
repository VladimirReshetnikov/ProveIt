import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowMultiplicity

/-!
# Determinant of the packed selected Hecke minor

The native matrix, unit, and multiplication words supply the three
tables for the same finite residue determinant. The selected columns
address the original block followed by the scalar identity block.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSelectedDeterminant

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open StandardArithmetic (eval_eq_single holds_lt eval_add eval_mul)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalRowMultiplicity (digitRows digit_rows_at subst_digitRows)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open HeckeColengthPackedMinor
  (modulus width order matrixWord unitWord read_digit selectedMinor subst_selectedMinor read_selected_minor_coordinate)
open HeckeColengthPackedProducts
  (productTable subst_productTable packedProductDigit product_table_coordinate_at)
open HeckeColengthResidueAlgebra (readResidueVector)
open HeckeColengthResidueDeterminant
  (residueDeterminant subst_residueDeterminant residue_determinant_reads_det residueMatrix)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 300000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Decode a packed length-`D` word in the same little-endian base
used for the original unit and the bounded quotient candidate. -/
abbrev residueWordVector (q D W : PTm k) : PTm k := digitRows q D W

theorem residue_word_vector_at (q D W l : PTm k) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] entry (residueWordVector q D W) l ≐ digit q W l :=
  digit_rows_at q W hl

theorem read_residue_word_vector_at (q D W : PTm k) (e : Fin k → ℕ)
    (hq : 0 < termValue q e) (l : Fin (termValue D e)) :
    termValue (entry (residueWordVector q D W) (num l.val)) e =
      (termValue W e / (termValue q e)^l.val) % termValue q e := by
  rw [eval_eq_single e ((holds_lt _ _ e).2 (by simpa only [eval_numeral] using l.isLt))
    (residue_word_vector_at q D W (num l.val) Prf.hyp0), read_digit _ _ _ e hq, eval_numeral]

private theorem read_product_table_at (P C : PTm k) (e : Fin k → ℕ)
    (hq : 0 < termValue (modulus P) e) (i j l : Fin (termValue (width P) e)) :
    termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e =
      (termValue C e / (termValue (modulus P) e)^
        (l.val + termValue (width P) e*(j.val + termValue (width P) e*i.val))) %
          termValue (modulus P) e := by
  let Δ := [lt (num l.val) (width P), lt (num j.val) (width P), lt (num i.val) (width P)]
  have proof := product_table_coordinate_at (Γ := Δ) P C (num i.val) (num j.val) (num l.val)
    Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0
  have hi := (holds_lt (num i.val) (width P) e).2 (by simpa only [eval_numeral] using i.isLt)
  have hj := (holds_lt (num j.val) (width P) e).2 (by simpa only [eval_numeral] using j.isLt)
  have hl := (holds_lt (num l.val) (width P) e).2 (by simpa only [eval_numeral] using l.isLt)
  have h := naturalTerms_sound proof e (by simp [Δ, hi, hj, hl])
  change termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e =
    termValue (packedProductDigit P C (num i.val) (num j.val) (num l.val)) e at h
  rw [h, packedProductDigit, read_digit _ _ _ e hq]
  simp only [eval_add, eval_mul, eval_numeral]

/-- Evaluate the selected minor using the literal matrix, product
tensor and unit words from the same input. -/
def selectedDeterminant (P v W C : PTm k) : PTm k :=
  residueDeterminant (modulus P) (productTable P C) (width P)
    (residueWordVector (modulus P) (width P) (unitWord P))
    (selectedMinor P v W) (order P)

ipra_subst selectedDeterminant [residueWordVector, subst_residueDeterminant, subst_productTable,
  subst_digitRows, subst_selectedMinor, subst_fstT, subst_sndT]

/-- The finite residue matrix read directly from the native packed
words in row-major order. -/
noncomputable def packedSelectedMatrix {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (v W : PTm k)
    (basis : Fin (termValue (width P) e) → K) :
    Matrix (Fin (termValue (order P) e)) (Fin (termValue (order P) e)) K :=
  fun i j =>
    let q := termValue (modulus P) e
    let d := termValue (width P) e
    let m := termValue (order P) e
    let c := (termValue W e / (m+m)^j.val) % (m+m)
    ∑ l : Fin d, φ ((if c < m then
      (termValue (matrixWord P) e / q^(l.val + d*(c + m*i.val))) % q
    else if i.val = c-m then
      (termValue v e * ((termValue (unitWord P) e / q^l.val) % q)) % q
    else 0 : ℕ) : ZMod q) * basis l

theorem residue_matrix_eq_packed_selected_matrix {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (v W : PTm k)
    (hq : 0 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K) :
    residueMatrix φ (selectedMinor P v W) (order P) (width P) basis =
      packedSelectedMatrix φ v W basis := by
  ext i j
  dsimp only [residueMatrix, packedSelectedMatrix, readResidueVector]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [read_selected_minor_coordinate P v W (num i.val) (num j.val) (num l.val) e hq
    (by simpa only [eval_numeral] using i.isLt) (by simpa only [eval_numeral] using j.isLt)
    (by simpa only [eval_numeral] using l.isLt)]
  simp only [eval_numeral]

/-- The object determinant reads as the original packed minor's
determinant in every residue algebra realizing these specific unit
and multiplication words. -/
theorem selected_determinant_reads_det {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (v W C : PTm k)
    (hq : 0 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (hTable : ∀ i j, let q := termValue (modulus P) e
      let d := termValue (width P) e
      basis i * basis j = ∑ l : Fin d,
        φ ((((termValue C e / q^(l.val + d*(j.val + d*i.val))) % q) : ℕ) : ZMod q) * basis l)
    (hUnit : let q := termValue (modulus P) e
      ∑ l, φ (((termValue (unitWord P) e / q^l.val) % q : ℕ) : ZMod q) * basis l = 1) :
    readResidueVector φ (selectedDeterminant P v W C) (width P) basis =
      (packedSelectedMatrix φ v W basis).det := by
  unfold selectedDeterminant
  rw [residue_determinant_reads_det φ _ _ _ _ _ hq basis]
  · rw [residue_matrix_eq_packed_selected_matrix φ v W hq basis]
  · intro i j
    simpa only [read_product_table_at P C e hq] using hTable i j
  · simpa only [readResidueVector, read_residue_word_vector_at _ _ _ e hq] using hUnit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSelectedDeterminant
