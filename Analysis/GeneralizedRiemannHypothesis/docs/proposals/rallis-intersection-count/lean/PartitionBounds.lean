import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Numerical lemmas for the direct count of self-dual lattices.
The input list is a partition in decreasing order. -/
namespace RallisIntersection

def minSum (x : ℕ) (ys : List ℕ) : ℕ := (ys.map (min x)).sum

def homExponent (xs : List ℕ) : ℕ := (xs.map (fun x => minSum x xs)).sum

def weightedRows (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => k*x + weightedRows (k+1) xs

private theorem minSum_of_ge (x : ℕ) (ys : List ℕ) (h : ∀ y ∈ ys, y ≤ x) :
    minSum x ys = ys.sum := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have h' : ∀ z ∈ ys, z ≤ x := fun z hz => h z (by simp [hz])
    simp [minSum, min_eq_right (h y (by simp))] at ih ⊢
    exact ih h'

private theorem add_column (x : ℕ) (ys zs : List ℕ) (h : ∀ y ∈ ys, y ≤ x) :
    (ys.map (fun y => minSum y (x :: zs))).sum =
      ys.sum + (ys.map (fun y => minSum y zs)).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have ht := ih (fun z hz => h z (by simp [hz]))
    simp only [List.map_cons, List.sum_cons]
    rw [ht]
    simp only [minSum, List.map_cons, List.sum_cons, min_eq_left (h y (by simp))]
    omega

theorem homExponent_cons (x : ℕ) (xs : List ℕ) (h : ∀ y ∈ xs, y ≤ x) :
    homExponent (x :: xs) = x + 2 * xs.sum + homExponent xs := by
  unfold homExponent
  simp only [List.map_cons, List.sum_cons]
  rw [add_column x xs xs h]
  have ht : minSum x (x :: xs) = x + xs.sum := by
    change min x x + minSum x xs = _
    simp [minSum_of_ge x xs h]
  omega

private theorem weightedRows_succ (k : ℕ) (xs : List ℕ) :
    weightedRows (k+1) xs = weightedRows k xs + xs.sum := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [weightedRows, List.sum_cons]
    rw [ih (k+1), Nat.add_mul, Nat.one_mul]
    omega

/-- The exact exponent identity that makes the rank threshold M = 2n+1 sufficient. -/
theorem exponent_identity (xs : List ℕ) (h : xs.Pairwise (· ≥ ·)) :
    homExponent xs + xs.sum = 2 * weightedRows 1 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp h
    rw [homExponent_cons x xs hh, weightedRows, weightedRows_succ 1 xs, List.sum_cons]
    have := ih ht
    omega

/-- Bounds on the first row factor and every later row factor. -/
theorem inert_row_factors {q x : ℝ} (hq : 4 ≤ q) (hx : q ^ 2 ≤ x) :
    q / ((q - 1) * (q - 1)) ≤ 4/9 ∧ q / ((q - 1) * (x - 1)) ≤ 4/45 := by
  have hq' : 0 < q - 1 := by linarith
  have hx' : 0 < x - 1 := by nlinarith
  constructor
  · apply (div_le_iff₀ (mul_pos hq' hq')).2
    nlinarith [mul_nonneg (show 0 ≤ q-4 by linarith) (show 0 ≤ 4*q-1 by linarith)]
  · apply (div_le_iff₀ (mul_pos hq' hx')).2
    have h1 : 0 ≤ (q - 1) * (x - q^2) := mul_nonneg hq'.le (sub_nonneg.mpr hx)
    have h2 : 0 ≤ (q - 4) * (4*q^2 + 12*q - 1) := by
      apply mul_nonneg <;> nlinarith
    nlinarith

/-- Uniform bound on any finite sum under the two geometric bounds for the rank strata. -/
theorem rank_tail_bound (a : ℕ → ℝ) (hfirst : a 0 ≤ 4/9)
    (hstep : ∀ i, a (i+1) ≤ (4/45) * a i) (hnonneg : ∀ i, 0 ≤ a i) (N : ℕ) :
    ∑ i ∈ Finset.range N, a i ≤ 20/41 := by
  have aux (k : ℕ) : ∀ b : ℕ → ℝ, (∀ i, b (i+1) ≤ (4/45) * b i) →
      (∀ i, 0 ≤ b i) → (∑ i ∈ Finset.range k, b i) ≤ (45/41) * b 0 := by
    induction k with
    | zero => intro b _ hb; simp; linarith [hb 0]
    | succ k ih =>
      intro b hs hb
      have := ih (fun i => b (i+1)) (fun i => hs (i+1)) (fun i => hb (i+1))
      rw [Finset.sum_range_succ']
      linarith [hs 0]
  linarith [aux N a hstep hnonneg]

private theorem sum_nonnegative (xs : List ℝ) (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact add_nonneg (h x (by simp)) (ih (fun z hz => h z (by simp [hz])))

/-- Finite-product inequality used for the split local factors.
The hypotheses allow repeated factors and zeros. -/
theorem product_one_sub_ge (xs : List ℝ) (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    1 - xs.sum ≤ (xs.map (fun x => 1-x)).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hx'⟩ := h x (by simp)
    have ht := fun z (hz : z ∈ xs) => h z (by simp [hz])
    have hsum : 0 ≤ xs.sum := sum_nonnegative xs (fun z hz => (ht z hz).1)
    have hs := mul_le_mul_of_nonneg_left (ih ht) (sub_nonneg.mpr hx')
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    nlinarith [mul_nonneg hx hsum]

end RallisIntersection
#print axioms RallisIntersection.exponent_identity
#print axioms RallisIntersection.rank_tail_bound
#print axioms RallisIntersection.inert_row_factors
#print axioms RallisIntersection.product_one_sub_ge
