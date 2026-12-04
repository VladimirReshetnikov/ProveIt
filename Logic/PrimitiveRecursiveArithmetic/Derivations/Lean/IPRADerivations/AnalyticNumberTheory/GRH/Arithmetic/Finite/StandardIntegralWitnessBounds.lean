import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.Order.Units

/-!
# Explicit entry bounds for integer matrix witnesses

A right inverse provides a nonzero square column minor by multilinearity.
Reduce the entries of the given inverse modulo the determinant of that
minor. The remaining error is a multiple of this determinant. Correct
it on the selected columns using the adjugate of the minor.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardIntegralWitnessBounds

open scoped BigOperators

set_option autoImplicit false

private theorem abs_mul_entry_le {a b c : ℕ} (X : Matrix (Fin a) (Fin b) ℤ)
    (Y : Matrix (Fin b) (Fin c) ℤ) (M N : ℤ)
    (hX : ∀ i j, |X i j| ≤ M) (hY : ∀ i j, |Y i j| ≤ N) (i : Fin a) (j : Fin c) :
    |(X * Y) i j| ≤ (b : ℤ) * (M * N) := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x : Fin b, M * N := Finset.sum_le_sum fun x _ => by
      rw [abs_mul]
      exact mul_le_mul (hX i x) (hY x j) (abs_nonneg _) ((abs_nonneg _).trans (hX i x))
    _ = _ := by simp

private theorem abs_identity_entry_le {r : ℕ} (i j : Fin r) :
    |(1 : Matrix (Fin r) (Fin r) ℤ) i j| ≤ 1 := by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- A maximal square column minor is nonzero whenever the matrix has an integer right inverse. -/
theorem exists_nonzero_column_minor {r c : ℕ} (B : Matrix (Fin r) (Fin c) ℤ)
    (U : Matrix (Fin c) (Fin r) ℤ) (h : B * U = 1) :
    ∃ σ : Fin r → Fin c, (B.submatrix id σ).det ≠ 0 := by
  classical
  by_contra! zero
  let rows : Fin r → Fin c → Fin r → ℤ := fun i j => U j i • B.col j
  have col : (B * U).transpose = fun i => ∑ j, rows i j := by
    ext i j
    simp [rows, Matrix.mul_apply, Matrix.col, mul_comm]
  let alt := Matrix.detRowAlternating (R := ℤ) (n := Fin r)
  have hz : (B * U).transpose.det = 0 := calc
    _ = alt (fun i => ∑ j, rows i j) := by
      exact congrArg Matrix.det col
    _ = ∑ σ : Fin r → Fin c, alt (fun i => rows i (σ i)) :=
      alt.toMultilinearMap.map_sum rows
    _ = 0 := by
      refine Finset.sum_eq_zero fun σ _ => ?_
      change alt (fun i => U (σ i) i • B.col (σ i)) = 0
      rw [alt.map_smul_univ]
      have hmin : alt (fun i => B.col (σ i)) = 0 := by
        change ((B.submatrix id σ).transpose).det = 0
        rw [Matrix.det_transpose, zero σ]
      rw [hmin, smul_zero]
  rw [h, Matrix.transpose_one, Matrix.det_one] at hz
  exact one_ne_zero hz

/-- A Leibniz bound for the determinant and every entry of the adjugate. -/
def determinantBound (r : ℕ) (M : ℤ) : ℤ := (r.factorial : ℤ) * M ^ r

theorem abs_det_le_of_entries {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (M : ℤ)
    (hA : ∀ i j, |A i j| ≤ M) : |A.det| ≤ determinantBound r M := by
  classical
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), M ^ r := Finset.sum_le_sum fun σ _ => by
      change |(Equiv.Perm.sign σ : ℤ) * ∏ i, A (σ i) i| ≤ M ^ r
      have signAbs : |(Equiv.Perm.sign σ : ℤ)| = 1 :=
        Int.isUnit_iff_abs_eq.mp (Equiv.Perm.sign σ).isUnit
      rw [abs_mul, signAbs, one_mul, Finset.abs_prod]
      simpa using Finset.prod_le_prod (s := (Finset.univ : Finset (Fin r)))
        (fun i _ => abs_nonneg (A (σ i) i)) (fun i _ => hA (σ i) i)
    _ = _ := by simp [determinantBound, Fintype.card_perm]

private theorem abs_adjugate_le_of_entries {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (M : ℤ)
    (hM : 1 ≤ M) (hA : ∀ i j, |A i j| ≤ M) (i j : Fin r) : |A.adjugate i j| ≤ determinantBound r M := by
  rw [Matrix.adjugate_apply]
  refine abs_det_le_of_entries _ M ?_
  intro a b
  rw [Matrix.updateRow_apply]
  split
  · have unitRow : |(show Fin r → ℤ from Pi.single i 1) b| ≤ 1 := by
      by_cases h : b = i
      · subst b
        simpa only [Pi.single_eq_same, abs_one] using (le_refl (1 : ℤ))
      · simpa only [Pi.single_eq_of_ne h, abs_zero] using (by decide : (0 : ℤ) ≤ 1)
    exact unitRow.trans hM
  · exact hA a b

/-- The bound uses only the row count, column count, and a bound on the input entries. -/
def rightInverseEntryBound (r c : ℕ) (M : ℤ) : ℤ :=
  let E := determinantBound r M
  E + (r : ℤ) * ((r : ℤ) * (E * (1 + (c : ℤ) * (M * E))))

/-- An integer right inverse can be replaced by one with this explicit entry bound. -/
theorem exists_bounded_right_inverse {r c : ℕ} (B : Matrix (Fin r) (Fin c) ℤ) (M : ℤ)
    (hM : 1 ≤ M) (hB : ∀ i j, |B i j| ≤ M)
    (U : Matrix (Fin c) (Fin r) ℤ) (hU : B * U = 1) :
    ∃ V : Matrix (Fin c) (Fin r) ℤ, B * V = 1 ∧
      ∀ i j, |V i j| ≤ rightInverseEntryBound r c M := by
  classical
  obtain ⟨σ, nonzero⟩ := exists_nonzero_column_minor B U hU
  let A := B.submatrix id σ
  let K : Matrix (Fin c) (Fin r) ℤ := fun i j => if i = σ j then 1 else 0
  have hK : B * K = A := by
    ext i j
    simp [A, K, Matrix.mul_apply, mul_ite]
  have boundedK (i j) : |K i j| ≤ 1 := by
    by_cases h : i = σ j <;> simp [K, h]
  let δ := A.det
  let E := determinantBound r M
  have boundA (i j) : |A i j| ≤ M := hB i (σ j)
  have boundδ : |δ| ≤ E := abs_det_le_of_entries A M boundA
  have δne : δ ≠ 0 := nonzero
  have δpos : 1 ≤ |δ| := by
    have pos := abs_pos.mpr δne
    omega
  let U₀ : Matrix (Fin c) (Fin r) ℤ := fun i j => U i j % δ
  let Q : Matrix (Fin c) (Fin r) ℤ := fun i j => U i j / δ
  let G := B * Q
  have decomposition : U₀ + δ • Q = U := by
    ext i j
    exact Int.emod_add_mul_ediv (U i j) δ
  have correction : B * U₀ + δ • G = 1 := by
    calc
      _ = B * (U₀ + δ • Q) := by rw [Matrix.mul_add, Matrix.mul_smul]
      _ = 1 := by rw [decomposition, hU]
  have reduced (i j) : |U₀ i j| ≤ E := by
    change |U i j % δ| ≤ E
    rw [abs_of_nonneg (Int.emod_nonneg _ δne)]
    exact (Int.emod_lt_abs _ δne).le.trans boundδ
  have boundG (i j) : |G i j| ≤ 1 + (c : ℤ) * (M * E) := by
    have h := congrArg (fun X : Matrix (Fin r) (Fin r) ℤ => X i j) correction
    change (B * U₀) i j + δ * G i j = (1 : Matrix (Fin r) (Fin r) ℤ) i j at h
    have scale : δ * G i j = (1 : Matrix (Fin r) (Fin r) ℤ) i j - (B * U₀) i j := by omega
    calc
      _ ≤ |δ| * |G i j| := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right δpos (abs_nonneg (G i j))
      _ = |(1 : Matrix (Fin r) (Fin r) ℤ) i j - (B * U₀) i j| := by
        rw [← abs_mul, scale]
      _ ≤ |(1 : Matrix (Fin r) (Fin r) ℤ) i j| + |(B * U₀) i j| := abs_sub _ _
      _ ≤ _ := add_le_add (abs_identity_entry_le i j) (abs_mul_entry_le B U₀ M E hB reduced i j)
  refine ⟨U₀ + K * (A.adjugate * G), ?_, ?_⟩
  · rw [Matrix.mul_add, ← Matrix.mul_assoc B K, hK, ← Matrix.mul_assoc A A.adjugate,
      Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, correction]
  · intro i j
    change |U₀ i j + (K * (A.adjugate * G)) i j| ≤ _
    refine (abs_add_le _ _).trans (add_le_add (reduced i j) ?_)
    simpa only [one_mul] using abs_mul_entry_le K (A.adjugate * G) 1 _ boundedK
      (abs_mul_entry_le A.adjugate G E (1 + (c : ℤ) * (M * E))
        (abs_adjugate_le_of_entries A M hM boundA) boundG) i j

/-- The same bounded inverse makes the forward coordinates bounded as well. -/
theorem exists_bounded_witness_matrices {r c s : ℕ}
    (B : Matrix (Fin r) (Fin c) ℤ) (F : Matrix (Fin s) (Fin c) ℤ) (M : ℤ)
    (hM : 1 ≤ M) (hB : ∀ i j, |B i j| ≤ M) (hF : ∀ i j, |F i j| ≤ M)
    (U₀ : Matrix (Fin c) (Fin r) ℤ) (Z₀ : Matrix (Fin s) (Fin r) ℤ)
    (hU₀ : B * U₀ = 1) (hZ₀ : Z₀ * B = F) :
    ∃ (U : Matrix (Fin c) (Fin r) ℤ) (Z : Matrix (Fin s) (Fin r) ℤ),
      B * U = 1 ∧ Z * B = F ∧
      (∀ i j, |U i j| ≤ rightInverseEntryBound r c M) ∧
      (∀ i j, |Z i j| ≤ (c : ℤ) * (M * rightInverseEntryBound r c M)) := by
  obtain ⟨U, inverse, bound⟩ := exists_bounded_right_inverse B M hM hB U₀ hU₀
  have coordinates : F * U = Z₀ := by rw [← hZ₀, Matrix.mul_assoc, inverse, Matrix.mul_one]
  refine ⟨U, F * U, inverse, coordinates.symm ▸ hZ₀, ?_, ?_⟩
  · exact bound
  · exact abs_mul_entry_le F U M (rightInverseEntryBound r c M) hF bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardIntegralWitnessBounds
