import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.List.GetD
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# A finite prefix of reciprocal power-series coefficients

For constant coefficient one, the reciprocal is computed by repeatedly
appending one coefficient. Every step uses only the previous prefix
and input coefficients at indices at most the new index.
-/

open Finset

namespace PowerSeries

variable {R : Type*} [Ring R]

/-- The reciprocal coefficients from degree zero through `k`, given
the input coefficient function `r` and constant coefficient one. -/
def inverseOnePrefix (r : ℕ → R) : ℕ → List R
  | 0 => [1]
  | k + 1 =>
    let row := inverseOnePrefix r k
    row ++ [-(∑ i ∈ range (k + 1), r (i + 1) * row.getD (k - i) 0)]

@[simp]
theorem inverseOnePrefix_length (r : ℕ → R) (k : ℕ) :
    (inverseOnePrefix r k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [inverseOnePrefix, ih]

/-- Coefficients above the cutoff are immaterial to the computation. -/
theorem inverseOnePrefix_congr {r s : ℕ → R} {k : ℕ}
    (h : ∀ i ≤ k, r i = s i) : inverseOnePrefix r k = inverseOnePrefix s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hPrev : inverseOnePrefix r k = inverseOnePrefix s k :=
      ih fun i hi ↦ h i (hi.trans (Nat.le_succ k))
    simp only [inverseOnePrefix, hPrev]
    apply congrArg (fun a : R ↦ inverseOnePrefix s k ++ [-a])
    refine sum_congr rfl fun i hi ↦ ?_
    rw [h (i + 1) (Nat.succ_le_of_lt (mem_range.1 hi))]

/-- The same recurrence computes the prefix after any ring map,
in particular after reduction to a residue ring. -/
theorem inverseOnePrefix_map {S : Type*} [Ring S] (f : R →+* S) (r : ℕ → R) (k : ℕ) :
    (inverseOnePrefix r k).map f = inverseOnePrefix (f ∘ r) k := by
  induction k with
  | zero => simp [inverseOnePrefix]
  | succ k ih =>
    have hGet (i : ℕ) : f ((inverseOnePrefix r k).getD i 0) =
        (inverseOnePrefix (f ∘ r) k).getD i 0 := by
      rw [← ih]
      simpa only [map_zero] using
        (List.getD_map (l := inverseOnePrefix r k) (d := (0 : R)) (n := i) f).symm
    simp only [inverseOnePrefix, List.map_append, List.map_cons, List.map_nil, ih,
      map_neg, map_sum, map_mul, hGet, Function.comp_apply]

theorem coeff_invOfUnit_one_succ (φ : R⟦X⟧) (k : ℕ) :
    coeff (k + 1) (φ.invOfUnit 1) =
      -(∑ i ∈ range (k + 1), coeff (i + 1) φ * coeff (k - i) (φ.invOfUnit 1)) := by
  rw [coeff_invOfUnit, ite_eq_right (Nat.succ_ne_zero k)]
  simp only [inv_one, Units.val_one, neg_one_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
  simp only [Nat.sub_zero, lt_self_iff_false, ite_false, add_zero]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have h : k - i < k + 1 := (Nat.sub_le _ _).trans_lt (Nat.lt_succ_self k)
  simp only [Nat.add_sub_add_right, ite_eq_left h]

/-- Each live entry is exactly the coefficient of the formal
reciprocal with constant coefficient one. -/
theorem inverseOnePrefix_getD (φ : R⟦X⟧) {k i : ℕ} (hi : i ≤ k) :
    (inverseOnePrefix (fun j ↦ coeff j φ) k).getD i 0 = coeff i (φ.invOfUnit 1) := by
  induction k generalizing i with
  | zero =>
    have h : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    simp [inverseOnePrefix, coeff_invOfUnit]
  | succ k ih =>
    rw [inverseOnePrefix]
    by_cases h : i ≤ k
    · rw [List.getD_append _ _ _ _ (by simpa using Nat.lt_succ_of_le h)]
      exact ih h
    · have hEq : i = k + 1 := by omega
      subst i
      rw [List.getD_append_right _ _ _ _ (by simp), inverseOnePrefix_length, Nat.sub_self,
        coeff_invOfUnit_one_succ]
      simp only [List.getD_cons_zero]
      congr 1
      exact sum_congr rfl fun j _ ↦ congrArg (coeff (j + 1) φ * ·) (ih (Nat.sub_le _ _))

end PowerSeries
