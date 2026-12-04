import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthSearchDivisibility
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthRawWordEdge
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Read the selected augmented columns in the same order as the
original source matrix and its scalar identity block. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSelectedColumnReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open RiemannIPRA (termValue)
open HeckeColengthPackedMinor (modulus width order unitWord matrixWord)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthQuotientSearch (selectedQuotientSearch searchLimit)
open HeckeColengthRawWordEdge (readRawRow)
open HeckeColengthResidueAlgebra (readResidueVector)
open HeckeColengthSearchDivisibility (selected_quotient_search_iff_dvd)
open HeckeColengthSelectedDeterminant (packedSelectedMatrix residueWordVector read_residue_word_vector_at)
open RuntimeDeterminantPermutationReading (digits_of_list)
open StandardArithmetic (eval_add eval_mul)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 630000

variable {k : ℕ} {P : PTm k} {ν : Fin k → ℕ} {K : Type*} [CommRing K]

private def columnAddress {m : ℕ} : Fin m ⊕ Fin m → ℕ :=
  Sum.elim Fin.val (fun j => m + j.val)

/-- Every original selection of augmented columns has a literal
bounded selector word in the search's radix and order. -/
private theorem exists_packed_column_selection {m : ℕ} (s : Fin m → Fin m ⊕ Fin m) :
    ∃ W < (m+m)^m, ∀ j, (W / (m+m)^j.val) % (m+m) = columnAddress (s j) := by
  let digits := List.ofFn fun j => columnAddress (s j)
  have each : ∀ a ∈ digits, a < m+m := by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    cases h : s j with
    | inl i => exact (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m m))
    | inr i => simpa only [columnAddress, h, Sum.elim_inr, Nat.add_lt_add_iff_left] using i.isLt
  refine ⟨Nat.ofDigits (m+m) digits, ?_, ?_⟩
  · by_cases h : m = 0
    · subst m
      simp [digits]
    · have base : 1 < m+m := by omega
      simpa only [digits, List.length_ofFn] using Nat.ofDigits_lt_base_pow_length base each
  · intro j
    have base : 1 < m+m := by have := j.isLt; omega
    have live : j.val < digits.length := by simpa only [digits, List.length_ofFn] using j.isLt
    exact (digits_of_list _ base digits j.val live each).trans (List.getElem_ofFn ..)

/-- The selected matrix on the literal encoded columns is exactly the
source matrix augmented by its scalar identity block. -/
theorem exists_packed_selected_source_matrix (φ : ZMod (termValue (modulus P) ν) →+* K)
    (v : PTm k) (hq : 0 < termValue (modulus P) ν)
    (basis : Fin (termValue (width P) ν) → K) (unit : readResidueVector φ (residueWordVector (modulus P) (width P) (unitWord P)) (width P) basis = 1)
    (source : Matrix (Fin (termValue (order P) ν)) (Fin (termValue (order P) ν)) K)
    (rows : ∀ i j, readRawRow φ (matrixWord P) (num j.val + order P*num i.val) basis = source i j)
    (select : Fin (termValue (order P) ν) → Fin (termValue (order P) ν) ⊕ Fin (termValue (order P) ν)) :
    let m := termValue (order P) ν
    ∃ W < (m+m)^m,
      packedSelectedMatrix φ v (num W) basis =
        (Matrix.fromCols source (φ (termValue v ν) • (1 : Matrix (Fin m) (Fin m) K))).submatrix id select := by
  classical
  intro m
  let q := termValue (modulus P) ν
  let d := width P
  obtain ⟨W, bound, addresses⟩ := exists_packed_column_selection select
  refine ⟨W, bound, ?_⟩
  ext i j
  have digit := addresses j
  dsimp only [packedSelectedMatrix]
  rw [eval_numeral, digit]
  cases h : select j with
  | inl c =>
    simp only [h, columnAddress, Sum.elim_inl, if_pos c.isLt,
      Matrix.submatrix_apply, id_eq, Matrix.fromCols, Matrix.of_apply]
    simpa only [readRawRow, eval_add, eval_mul, eval_numeral] using rows i c
  | inr c =>
    have right : ¬termValue (order P) ν+c.val < termValue (order P) ν := Nat.not_lt.mpr (Nat.le_add_right _ _)
    simp only [h, columnAddress, Sum.elim_inr, if_neg right, Nat.add_sub_cancel_left,
      Matrix.submatrix_apply, id_eq, Matrix.fromCols, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases same : i = c
    · subst c
      simp only [if_true, _root_.mul_one]
      have unitDigits : ∑ l : Fin (termValue d ν),
          φ (((termValue (unitWord P) ν / q^l.val) % q : ℕ) : ZMod q) * basis l = 1 := by
        simpa only [readResidueVector, read_residue_word_vector_at _ _ _ ν hq] using unit
      simp_rw [ZMod.natCast_mod, Nat.cast_mul, map_mul, _root_.mul_assoc]
      rw [← Finset.mul_sum, unitDigits, _root_.mul_one]
    · have away : i.val ≠ c.val := mt Fin.ext same
      simp [same, away]

/-- The original selected source determinant pays the bounded search
in any matching realization of the actual finite packet. -/
theorem selected_search_of_original_minor (φ : ZMod (termValue (modulus P) ν) →+* K)
    (C v a : PTm k) (hq : 1 < termValue (modulus P) ν)
    (basis : Fin (termValue (width P) ν) → K)
    (isBasis : Function.Bijective fun u : Fin (termValue (width P) ν) → ZMod (termValue (modulus P) ν) =>
      ∑ l, φ (u l) * basis l)
    (table : ∀ i j, basis i * basis j = ∑ l, φ (termValue
      (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) ν) * basis l)
    (unit : readResidueVector φ (residueWordVector (modulus P) (width P) (unitWord P)) (width P) basis = 1)
    (source : Matrix (Fin (termValue (order P) ν)) (Fin (termValue (order P) ν)) K)
    (rows : ∀ i j, readRawRow φ (matrixWord P) (num j.val + order P*num i.val) basis = source i j)
    (select : Fin (termValue (order P) ν) → Fin (termValue (order P) ν) ⊕ Fin (termValue (order P) ν))
    (paid : ((Matrix.fromCols source (φ (termValue v ν) • 1)).submatrix id select).det ∣ φ (termValue a ν)) :
    termValue (selectedQuotientSearch P C v a) ν < termValue (searchLimit P) ν := by
  obtain ⟨W, bound, read⟩ := exists_packed_selected_source_matrix φ v (Nat.zero_lt_of_lt hq) basis unit source rows select
  exact (selected_quotient_search_iff_dvd φ C v a hq basis isBasis table unit).2 ⟨W, bound, read.symm ▸ paid⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSelectedColumnReading
