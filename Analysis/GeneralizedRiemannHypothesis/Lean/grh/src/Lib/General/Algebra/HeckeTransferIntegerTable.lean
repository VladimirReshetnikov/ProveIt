import Lib.General.Algebra.HeckeTransferIntegerCoefficients
import Mathlib.Data.List.OfFn

/-!
# Finite integer tables for the Hecke transfer

The polynomial coefficients are computed by successive multiplication
by the linear factors. The reciprocal recurrence and sign and norm
factors then give the triangular table of integer coefficients.
-/

open Finset

namespace PowerSeries

private theorem getD_ofFn_of_lt {α : Type*} {k i : ℕ} (f : Fin k → α) (d : α)
    (hi : i < k) : (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-- Keep degrees zero through the cutoff while multiplying the
integer factors `1 - q^k z^rank X` in their original order. -/
def heckeTransferFactorPrefix (q z rank : ℕ) : ℕ → ℕ → List ℤ
  | 0, cutoff => List.ofFn fun i : Fin (cutoff + 1) ↦ if i.val = 0 then 1 else 0
  | width + 1, cutoff =>
    let row := heckeTransferFactorPrefix q z rank width cutoff
    let scale := (q : ℤ) ^ width * (z : ℤ) ^ rank
    List.ofFn fun i : Fin (cutoff + 1) ↦
      row.getD i.val 0 - if 1 ≤ i.val then row.getD (i.val - 1) 0 * scale else 0

@[simp]
theorem heckeTransferFactorPrefix_length (q z rank width cutoff : ℕ) :
    (heckeTransferFactorPrefix q z rank width cutoff).length = cutoff + 1 := by
  cases width <;> simp [heckeTransferFactorPrefix]

theorem heckeTransferFactorPrefix_getD (q z rank width cutoff : ℕ) {i : ℕ} (hi : i ≤ cutoff) :
    (heckeTransferFactorPrefix q z rank width cutoff).getD i 0 =
      coeff i (heckeTransferFactors q z rank width (1 : ℤ)) := by
  induction width generalizing i with
  | zero =>
    simp only [heckeTransferFactorPrefix, getD_ofFn_of_lt _ _ (Nat.lt_succ_of_le hi),
      heckeTransferFactors, range_zero, prod_empty, coeff_one]
  | succ width ih =>
    let P := heckeTransferFactors q z rank width (1 : ℤ)
    let scale : ℤ := (q : ℤ) ^ width * (z : ℤ) ^ rank
    have hProduct : heckeTransferFactors q z rank (width + 1) (1 : ℤ) =
        P - (P * C scale) * X := by
      simp only [P, scale, heckeTransferFactors, prod_range_succ, mul_one, mul_sub, mul_assoc]
    have hShift : coeff i ((P * C scale) * X) =
        if 1 ≤ i then coeff (i - 1) P * scale else 0 := by
      simpa only [pow_one, coeff_mul_C] using coeff_mul_X_pow' (P * C scale) 1 i
    rw [hProduct, map_sub, hShift]
    simp only [heckeTransferFactorPrefix, getD_ofFn_of_lt _ _ (Nat.lt_succ_of_le hi), P, scale,
      ih hi, ih ((Nat.sub_le i 1).trans hi)]

/-- The original reciprocal recurrence receives the computed finite
factor coefficients, through the same cutoff. -/
def heckeTransferIntegerReciprocalPrefix (q z rank width cutoff : ℕ) : List ℤ :=
  let row := heckeTransferFactorPrefix q z rank width cutoff
  inverseOnePrefix (fun j ↦ row.getD j 0) cutoff

@[simp]
theorem heckeTransferIntegerReciprocalPrefix_length (q z rank width cutoff : ℕ) :
    (heckeTransferIntegerReciprocalPrefix q z rank width cutoff).length = cutoff + 1 :=
  inverseOnePrefix_length _ _

theorem heckeTransferIntegerReciprocalPrefix_eq (q z rank width cutoff : ℕ) :
    heckeTransferIntegerReciprocalPrefix q z rank width cutoff =
      inverseOnePrefix (fun j ↦ coeff j (heckeTransferFactors q z rank width (1 : ℤ))) cutoff := by
  apply inverseOnePrefix_congr
  exact fun i hi ↦ heckeTransferFactorPrefix_getD q z rank width cutoff hi

/-- The signed triangular table has row `i` of length `i + 1`.
Every row reads the same computed reciprocal prefix. -/
def heckeTransferIntegerTable (q z rank width cutoff : ℕ) : List (List ℤ) :=
  let row := heckeTransferIntegerReciprocalPrefix q z rank width cutoff
  List.ofFn fun i : Fin (cutoff + 1) ↦
    List.ofFn fun i' : Fin (i.val + 1) ↦
      (-1) ^ (i.val + i'.val) * (q : ℤ) ^ i'.val.choose 2 * row.getD (i.val - i'.val) 0

@[simp]
theorem heckeTransferIntegerTable_length (q z rank width cutoff : ℕ) :
    (heckeTransferIntegerTable q z rank width cutoff).length = cutoff + 1 := by
  simp [heckeTransferIntegerTable]

theorem heckeTransferIntegerTable_row_length (q z rank width cutoff : ℕ) {i : ℕ}
    (hi : i ≤ cutoff) : ((heckeTransferIntegerTable q z rank width cutoff).getD i []).length =
      i + 1 := by
  simp only [heckeTransferIntegerTable, getD_ofFn_of_lt _ _ (Nat.lt_succ_of_le hi),
    List.length_ofFn]

theorem heckeTransferIntegerTable_getD (q z rank width cutoff : ℕ) {i i' : ℕ}
    (hi : i ≤ cutoff) (hi' : i' ≤ i) :
    ((heckeTransferIntegerTable q z rank width cutoff).getD i []).getD i' 0 =
      (-1) ^ (i + i') * (q : ℤ) ^ i'.choose 2 *
        (heckeTransferIntegerReciprocalPrefix q z rank width cutoff).getD (i - i') 0 := by
  simp only [heckeTransferIntegerTable, getD_ofFn_of_lt _ _ (Nat.lt_succ_of_le hi),
    getD_ofFn_of_lt _ _ (Nat.lt_succ_of_le hi')]

end PowerSeries
