import OrderedNodes

/-! Entrywise norm budgets for the explicit stationary flag and isometric columns.
The only metric inputs are the unit separation of nodes and the bounds D on left
nodes and cross differences. -/

noncomputable section
open Finset Polynomial Lagrange

namespace StationaryQuadrature

variable {L m d : ℕ} (x : Fin L → ℝ) (y : Fin m → ℝ) {D : ℝ}

private theorem abs_nodal_lower {n : ℕ} (u : Fin n → ℝ) (t : ℝ)
    (h : ∀ i, 1 ≤ |t - u i|) : 1 ≤ |(nodal univ u).eval t| := by
  rw [eval_nodal, abs_prod]
  exact one_le_prod₀ (fun i _ ↦ h i)

private theorem abs_nodal_upper {n : ℕ} (u : Fin n → ℝ) (t : ℝ)
    (h : ∀ i, |t - u i| ≤ D) : |(nodal univ u).eval t| ≤ D ^ n := by
  rw [eval_nodal, abs_prod]
  simpa using prod_le_prod₀ (s := univ) (fun i _ ↦ abs_nonneg (t-u i)) (fun i _ ↦ h i)

private theorem abs_den_lower {n : ℕ} (u : Fin n → ℝ)
    (h : Pairwise fun i j ↦ 1 ≤ |u i - u j|) (i : Fin n) : 1 ≤ |den u i| := by
  rw [den, abs_prod]
  exact one_le_prod₀ fun j hj ↦ h (ne_of_mem_erase hj).symm

/-- This includes all powers applied to the first flag column up to order 2d. -/
theorem flag_entry_bound (hL : L = m + 2*d + 1) (hD : 1 ≤ D)
    (hx : Pairwise fun i j ↦ 1 ≤ |x i - x j|) (hlo : ∀ i j, 1 ≤ |x i-y j|)
    (hhi : ∀ i j, |x i-y j| ≤ D) (hxD : ∀ i, |x i| ≤ D)
    (i : Fin L) {a : ℕ} (ha : a ≤ 2*d) :
    |ev (Sum.elim x y) (flagColumn (Sum.elim x y) a) (.inl i)| ≤ D ^ L := by
  have hq := abs_nodal_lower y (x i) (hlo i)
  have hden : 1 ≤ √|den (Sum.elim x y) (.inl i)| := by
    rw [den_left, abs_mul, Real.one_le_sqrt]
    exact one_le_mul_of_one_le_of_one_le (abs_den_lower x hx i) hq
  change |((X ^ a * nodal univ y).eval (x i)) / (√|den (Sum.elim x y) (.inl i)|)| ≤ _
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), eval_mul, eval_pow, eval_X, abs_mul, abs_pow]
  calc
    _ ≤ |x i| ^ a * |(nodal univ y).eval (x i)| :=
      div_le_self (mul_nonneg (pow_nonneg (abs_nonneg _) _) (abs_nonneg _)) hden
    _ ≤ D ^ a * D ^ m :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hxD i) _) (abs_nodal_upper y _ (hhi i))
        (abs_nonneg _) (pow_nonneg (by linarith) _)
    _ ≤ D ^ L := by rw [← pow_add]; exact pow_le_pow_right₀ hD (by omega)

private theorem sqrt_ratio_budget {A B W V Z : ℝ} (ha : 0 ≤ A)
    (hb : 1 ≤ B) (hw : 1 ≤ W) (hv : 1 ≤ V) (hz : 1 ≤ Z) :
    (√(A*B) * (W * (B⁻¹ * Z⁻¹)) / √(V*W)) ^ 2 ≤ A * W := by
  have hb0 : 0 < B := lt_of_lt_of_le zero_lt_one hb
  have hv0 : 0 < V := lt_of_lt_of_le zero_lt_one hv
  have hw0 : 0 < W := lt_of_lt_of_le zero_lt_one hw
  have hz0 : 0 < Z := lt_of_lt_of_le zero_lt_one hz
  calc
    _ = A * W / (B * V * Z ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg ha hb0.le),
        Real.sq_sqrt (mul_nonneg hv0.le hw0.le)]
      field_simp
    _ ≤ _ := div_le_self (mul_nonneg ha hw0.le)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb hv) (one_le_pow₀ hz))

/-- Coordinate bounds for the normalized Lagrange sections. -/
theorem small_entry_bound (hL : L = m + 2*d + 1) (hD : 1 ≤ D)
    (hx : Pairwise fun i j ↦ 1 ≤ |x i - x j|) (hy : Pairwise fun i j ↦ 1 ≤ |y i - y j|)
    (hlo : ∀ i j, 1 ≤ |x i-y j|) (hhi : ∀ i j, |x i-y j| ≤ D)
    (i : Fin L) (j : Fin m) :
    |ev (Sum.elim x y) (smallColumn (Sum.elim x y) j) (.inl i)| ≤ D ^ L := by
  have hij : x i ≠ y j := by
    have h := hlo i j
    rintro heq
    rw [heq, sub_self, abs_zero] at h
    linarith
  have hval := eval_basis_not_at_node (s := univ) (v := y) (mem_univ j) hij
  have hwt : nodalWeight univ y j = (den y j)⁻¹ := by simp [nodalWeight, den]
  rw [hwt] at hval
  change |(C (√|den (Sum.elim x y) (.inr j)|) * Lagrange.basis univ y j).eval (x i) /
    (√|den (Sum.elim x y) (.inl i)|)| ≤ _
  rw [eval_mul, eval_C, hval, den_left, den_right]
  simp only [abs_div, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsq := sqrt_ratio_budget (A := |(nodal univ x).eval (y j)|) (abs_nonneg _)
    (abs_den_lower y hy j) (abs_nodal_lower y _ (hlo i)) (abs_den_lower x hx i) (hlo i j)
  have hup := abs_nodal_upper x (y j) (fun k ↦ by simpa [abs_sub_comm] using hhi k j)
  have hsup := mul_le_mul hup (abs_nodal_upper y (x i) (hhi i))
    (abs_nonneg _) (pow_nonneg (by linarith : 0 ≤ D) _)
  have hf : D ^ L * D ^ m ≤ (D ^ L)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (by omega)) (pow_nonneg (by linarith) _)
  exact le_of_sq_le_sq (hsq.trans (hsup.trans hf)) (pow_nonneg (by linarith) _)

end StationaryQuadrature
