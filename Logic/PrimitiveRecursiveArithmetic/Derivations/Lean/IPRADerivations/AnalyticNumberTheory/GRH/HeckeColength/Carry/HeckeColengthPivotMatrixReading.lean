import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPivotMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Read the carrying matrix and its determinant in the residue algebra
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPivotMatrixReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open HeckeColengthPackedMinor (modulus width unitWord read_digit)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthSelectedDeterminant (residueWordVector read_residue_word_vector_at)
open HeckeColengthQuotientWitness (scaledUnit read_scaled_unit quotientWitnessBit quotient_witness_complete)
open HeckeColengthResidueAlgebra (readResidueVector read_residue_vector_of_value_eq)
open HeckeColengthResidueDeterminant (residueMatrix residueDeterminant residue_determinant_reads_det)
open HeckeColengthPivotMatrix
  (unitVector zeroVector negativeWord negative_word_at rowQuotient pivotCell pivotMatrix pivot_matrix_cell_at)
open StandardArithmetic (eval_eq_single eval_add eval_mul eval_rem eval_monus eval_zero holds_lt)
open StandardEuclideanReading (eval_eqb)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {k : ℕ}

private theorem read_zero_vector {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (hq : 0 < termValue (modulus P) e)
    (basis : Fin (termValue (width P) e) → K) :
    readResidueVector φ (zeroVector P) (width P) basis = 0 := by
  unfold readResidueVector
  simp only [read_residue_word_vector_at _ _ _ e hq, eval_zero, Nat.zero_div, Nat.zero_mod,
    Nat.cast_zero, map_zero, MulZeroClass.zero_mul, Finset.sum_const_zero]

/-- The computed negative quotient has its signed value in the
same residue basis as the original pivot product. -/
theorem read_negative_word {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (W : PTm k) (hq : 0 < termValue (modulus P) e)
    (basis : Fin (termValue (width P) e) → K) :
    readResidueVector φ (negativeWord P W) (width P) basis =
      -readResidueVector φ (residueWordVector (modulus P) (width P) W) (width P) basis := by
  unfold readResidueVector
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro l _
  have hl := (holds_lt (num l.val) (width P) e).2 (by simpa only [eval_numeral] using l.isLt)
  have h := eval_eq_single e hl (negative_word_at P W (num l.val) Prf.hyp0)
  change termValue (entry (negativeWord P W) (num l.val)) e =
    termValue (rem (monus (modulus P) (digit (modulus P) W (num l.val))) (modulus P)) e at h
  rw [h, eval_rem _ _ _ hq, ZMod.natCast_mod, eval_monus, read_digit _ _ _ e hq, eval_numeral,
    read_residue_word_vector_at _ _ _ e hq, Nat.cast_sub (Nat.mod_lt _ hq).le,
    ZMod.natCast_self, zero_sub, map_neg, neg_mul]

private theorem read_pivot_cell_code (P C F a p i j : PTm k) (e : Fin k → ℕ) :
    termValue (pivotCell P C F a p i j) e =
      if termValue j e = termValue p e then
        if termValue i e = termValue p e then termValue (scaledUnit P a) e
        else termValue (negativeWord P (rowQuotient P C F p i)) e
      else if termValue i e = termValue j e then termValue (unitVector P) e
      else termValue (zeroVector P) e := by
  simp only [pivotCell, sel, eval_eqb, eval_add, eval_mul, eval_monus]
  split_ifs <;> simp_all

private theorem read_matrix_cell_code (P C F a p n : PTm k) (e : Fin k → ℕ)
    (i j : Fin (termValue n e)) :
    termValue (cell (pivotMatrix P C F a p n) (num i.val) (num j.val)) e =
      termValue (pivotCell P C F a p (num i.val) (num j.val)) e := by
  let Δ := [lt (num j.val : PTm k) n, lt (num i.val : PTm k) n]
  have hi := (holds_lt (num i.val) n e).2 (by simpa only [eval_numeral] using i.isLt)
  have hj := (holds_lt (num j.val) n e).2 (by simpa only [eval_numeral] using j.isLt)
  exact naturalTerms_sound (pivot_matrix_cell_at (Γ := Δ) P C F a p n (num i.val) (num j.val)
    Prf.hyp0.wk Prf.hyp0) e (by simp [Δ, hi, hj])

/-- The literal residue table is the same identity column update used
by the source colength proof. -/
theorem read_pivot_matrix {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C F a p n : PTm k)
    (hq : 0 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (hUnit : readResidueVector φ (unitVector P) (width P) basis = 1)
    (hp : termValue p e < termValue n e) :
    residueMatrix φ (pivotMatrix P C F a p n) n (width P) basis =
      (1 : Matrix (Fin (termValue n e)) (Fin (termValue n e)) K).updateCol ⟨termValue p e, hp⟩
        (fun i ↦ if i.val = termValue p e then φ (termValue a e)
          else -readResidueVector φ
            (residueWordVector (modulus P) (width P) (rowQuotient P C F p (num i.val))) (width P) basis) := by
  ext i j
  dsimp only [residueMatrix]
  rw [Matrix.updateCol_apply]
  have code := (read_matrix_cell_code P C F a p n e i j).trans
    (read_pivot_cell_code P C F a p (num i.val) (num j.val) e)
  simp only [eval_numeral] at code
  have hCol : j = (⟨termValue p e, hp⟩ : Fin (termValue n e)) ↔ j.val = termValue p e := Fin.ext_iff
  by_cases hj : j.val = termValue p e
  · rw [if_pos (hCol.mpr hj)]
    rw [if_pos hj] at code
    by_cases hi : i.val = termValue p e
    · rw [if_pos hi] at ⊢ code
      exact (read_residue_vector_of_value_eq φ _ basis code).trans (read_scaled_unit φ a hq basis hUnit)
    · rw [if_neg hi] at ⊢ code
      exact (read_residue_vector_of_value_eq φ _ basis code).trans (read_negative_word φ _ hq basis)
  · rw [if_neg (mt hCol.mp hj)]
    rw [if_neg hj] at code
    by_cases hi : i = j
    · rw [if_pos (Fin.ext_iff.mp hi)] at code
      rw [Matrix.one_apply, if_pos hi]
      exact (read_residue_vector_of_value_eq φ _ basis code).trans hUnit
    · rw [if_neg (mt Fin.ext hi)] at code
      rw [Matrix.one_apply, if_neg hi]
      exact (read_residue_vector_of_value_eq φ _ basis code).trans (read_zero_vector φ hq basis)

/-- Read the actual residue determinant of the carrying table. It is
the prescribed local scalar, including when it is zero at the chosen
residue precision. -/
theorem read_pivot_determinant {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C F a p n : PTm k)
    (hq : 0 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (hTable : ∀ i j, basis i * basis j = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * basis l)
    (hUnit : readResidueVector φ (unitVector P) (width P) basis = 1)
    (hp : termValue p e < termValue n e) :
    readResidueVector φ
      (residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P)
        (pivotMatrix P C F a p n) n) (width P) basis = φ (termValue a e) := by
  rw [residue_determinant_reads_det φ _ _ _ _ _ hq basis hTable hUnit,
    read_pivot_matrix φ C F a p n hq basis hUnit hp]
  simp [← Matrix.cramer_apply, Matrix.cramer_one]

/-- The determinant of the actual carrying table passes the existing
finite quotient check with the original unit as witness. -/
theorem read_pivot_determinant_witness {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C F a p n : PTm k)
    (hq : 0 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (independent : Function.Injective
      (fun u : Fin (termValue (width P) e) → ZMod (termValue (modulus P) e) =>
        ∑ l, φ (u l) * basis l))
    (hTable : ∀ i j, basis i * basis j = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * basis l)
    (hUnit : readResidueVector φ (unitVector P) (width P) basis = 1)
    (hp : termValue p e < termValue n e) :
    termValue (quotientWitnessBit P C
      (residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P)
        (pivotMatrix P C F a p n) n) a (unitWord P)) e = 1 := by
  apply quotient_witness_complete φ _ _ _ _ hq basis independent hTable hUnit
  rw [read_pivot_determinant φ _ _ _ _ _ hq basis hTable hUnit hp, hUnit, _root_.mul_one]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPivotMatrixReading
