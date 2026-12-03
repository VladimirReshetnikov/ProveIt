import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
# Finite triangular composition for Hecke transfer

A row starts at the maximal index. Each stage sends an input index
only to smaller or equal indices, and the next row reads the bounded
previous row.
-/

open Finset

namespace New

variable {R : Type*} [Semiring R]

/-- The row for the first `e` triangular stage tables, starting at the
cutoff index and keeping only indices through the cutoff. -/
def triangularTransferPrefix (stage : ℕ → ℕ → ℕ → R) (cutoff : ℕ) : ℕ → List R
  | 0 => List.ofFn fun i : Fin (cutoff + 1) ↦ if i.val = cutoff then 1 else 0
  | e + 1 =>
    let row := triangularTransferPrefix stage cutoff e
    List.ofFn fun i' : Fin (cutoff + 1) ↦
      ∑ i ∈ Icc i'.val cutoff, row.getD i 0 * stage e i i'.val

@[simp]
theorem triangularTransferPrefix_length (stage : ℕ → ℕ → ℕ → R) (cutoff e : ℕ) :
    (triangularTransferPrefix stage cutoff e).length = cutoff + 1 := by
  cases e <;> simp [triangularTransferPrefix]

theorem triangularTransferPrefix_zero_getD (stage : ℕ → ℕ → ℕ → R) {cutoff i : ℕ}
    (hi : i ≤ cutoff) :
    (triangularTransferPrefix stage cutoff 0).getD i 0 = if i = cutoff then 1 else 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simp only [triangularTransferPrefix, List.getElem_ofFn]

theorem triangularTransferPrefix_succ_getD (stage : ℕ → ℕ → ℕ → R) {cutoff i' : ℕ}
    (hi' : i' ≤ cutoff) (e : ℕ) :
    (triangularTransferPrefix stage cutoff (e + 1)).getD i' 0 =
      ∑ i ∈ Icc i' cutoff, (triangularTransferPrefix stage cutoff e).getD i 0 * stage e i i' := by
  rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi')]
  simp only [triangularTransferPrefix, List.getElem_ofFn]

/-- A coefficient ring map commutes with the bounded stage composition. -/
theorem triangularTransferPrefix_map {S : Type*} [Semiring S] (f : R →+* S)
    (stage : ℕ → ℕ → ℕ → R) (cutoff e : ℕ) :
    (triangularTransferPrefix stage cutoff e).map f =
      triangularTransferPrefix (fun e i i' ↦ f (stage e i i')) cutoff e := by
  induction e with
  | zero =>
    simp only [triangularTransferPrefix, List.map_ofFn, Function.comp_def, apply_ite,
      map_one, map_zero]
  | succ e ih =>
    have hGet (i : ℕ) : f ((triangularTransferPrefix stage cutoff e).getD i 0) =
        (triangularTransferPrefix (fun e i i' ↦ f (stage e i i')) cutoff e).getD i 0 := by
      rw [← ih]
      simpa only [map_zero] using
        (List.getD_map (l := triangularTransferPrefix stage cutoff e)
          (d := (0 : R)) (n := i) f).symm
    simp only [triangularTransferPrefix, List.map_ofFn, Function.comp_def,
      map_sum, map_mul, hGet]

end New
