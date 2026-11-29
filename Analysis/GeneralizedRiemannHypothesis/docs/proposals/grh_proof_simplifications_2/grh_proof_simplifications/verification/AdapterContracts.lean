import WeightedShells
import Mathlib.Tactic.GRewrite
open MeasureTheory ENNReal
open scoped ENNReal
noncomputable section
namespace AdapterContracts
/-- Test the complete shell composition with imported project estimates as typed hypotheses. -/
theorem sumFromFrame {α J Gauge : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : J → Set α} {H : J → ℝ≥0∞} {positions : Set α} {ball : Gauge → Set α}
    {loss : Gauge → ℝ≥0∞} {L V e D Nm K B : ℝ≥0∞} {f major sqProd : α → ℝ≥0∞}
    {n v r : ℕ} (hn : 0 < n) (hL : 2 ≤ L)
    (hH : ∀ i, 1 ≤ H i) (hHtop : ∀ i, H i ≠ ∞)
    (hgauge : ∀ i, ∃ G : Gauge, S i ⊆ ball G ∧ loss G ≤ L * H i^2)
    (hpos : ∀ G, ball G ⊆ positions)
    (oneFrame : ∀ (G : Gauge) (U : Set α) (z : ℝ≥0∞), U ⊆ ball G →
      (∀ x ∈ U, f x^2 ≤ z^2 * sqProd x) →
      D * ∫⁻ x in U, f x ∂μ ≤ z * Nm * K * L^(1500000*n^3) * (loss G)^(25000*n^2) * B * L)
    (h_floor : ∀ x ∈ positions, major x^2 ≤ V^2 * sqProd x)
    (h_deep : ∀ i, ∀ x ∈ S i, ∀ t : ℝ≥0∞, t < 1 → L^(1200*n^2) ≤ t^(400*n^2)*H i →
        major x^2 ≤ (t^2)^v * V^2 * sqProd x)
    (h_cover : f.support ⊆ ⋃ i, S i) (h_sum : ∑' i, (H i)⁻¹ ^ (9*n) ≤ 2)
    (hf : ∀ x : α, f x ≤ major x)
    (h_gain : e < 1 → ∀ x ∈ positions, f x ^ 2 ≤ (V * e ^ v) ^ 2 * sqProd x)
    (hr : 9 * 10 ^ 7 * n ^ 4 + r ≤ v) :
    D * ∫⁻ x, f x ∂μ ≤ V * min 1 e ^ r * L ^ (4 * 10 ^ 8 * n ^ 4) * (Nm*K*B) := by
  have hL1 : 1 ≤ L := one_le_two.trans hL
  let a := 400 * n ^ 2
  let b := 1200 * n ^ 2
  let d := 50000 * n ^ 2
  let s := 9 * n
  let u := 1500000 * n ^ 3 + 25000 * n ^ 2 + 1
  let C := V * (Nm*K*B) * L ^ u
  have hv : r + a * (d + s) ≤ v := by
    dsimp [a, d, s]
    have := Nat.pow_le_pow_right hn (show 3 ≤ 4 by decide)
    grind
  have budget : u + b * (d + s) + 1 ≤ 4 * 10 ^ 8 * n ^ 4 := by
    dsimp [a, b, d, s, u]
    have h₁ : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
    have h₂ := Nat.pow_le_pow_right hn (show 2 ≤ 4 by decide)
    have h₃ := Nat.pow_le_pow_right hn (show 3 ≤ 4 by decide)
    grind
  have HH (i : J) : H i ≠ 0 := (one_pos.trans_le (hH i)).ne'
  have part (i : J) : D * ∫⁻ x in S i, f x ∂μ ≤
      (C * min 1 e ^ r * L ^ (b * (d+s))) * (H i)⁻¹ ^ s := by
    obtain ⟨G, hsub, hscale⟩ := hgauge i
    have pos {x} (hx : x ∈ S i) : x ∈ positions := hpos G (hsub hx)
    have frame {t : ℝ≥0∞} (ht : ∀ x ∈ S i,
        f x ^ 2 ≤ (V * t ^ v) ^ 2 * sqProd x) :
        D * ∫⁻ x in S i, f x ∂μ ≤ C * t ^ v * H i ^ d := by
      grw [oneFrame G _ _ hsub ht, hscale]
      dsimp [C, u, d]
      exact le_of_eq (by ring)
    apply WeightedShells.piece (a := a) (min_le_left 1 e) (HH i) (hHtop i)
      (by dsimp [a]; positivity) hv
    · apply frame
      intro x hx
      rcases lt_or_ge e 1 with h | h
      · simpa [min_eq_right h.le] using h_gain h x (pos hx)
      · rw [min_eq_left h, one_pow, mul_one]
        exact (pow_le_pow_left' (hf x) 2).trans (h_floor x (pos hx))
    · intro t ht hcost
      apply frame
      intro x hx
      grw [hf, h_deep i x hx t ht hcost]
      exact le_of_eq (by ring)
  have total := WeightedShells.cover (w := fun i ↦ (H i)⁻¹ ^ s)
    (fun i ↦ pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (hHtop i))) ofNat_ne_top h_sum h_cover part
  calc
    _ ≤ C * min 1 e ^ r * L ^ (b * (d+s)) * 2 := total
    _ ≤ V * min 1 e ^ r * L ^ (u + b*(d+s) + 1) * (Nm*K*B) := by
      grw [hL]
      dsimp [C]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      gcongr

/-- Test the subtype elaboration and the exact finite-ideal summation adapter. -/
theorem finiteIndex {Ideal α : Type*} (index : Ideal → ℕ) (pieces : Ideal → Set α)
    (support : Set α) (m n : ℕ) (hm : m < 9*n)
    (hz : ∑' J : {J : Ideal // index J ≠ 0}, (index J.val : ℝ≥0∞)⁻¹ ^ m ≤ 2)
    (hpoint : ∀ x ∈ support, ∃ J, index J ≠ 0 ∧ x ∈ pieces J) :
    (support ⊆ ⋃ J : {J : Ideal // index J ≠ 0}, pieces J.val) ∧
    ∑' J : {J : Ideal // index J ≠ 0}, (index J.val : ℝ≥0∞)⁻¹ ^ (9*n) ≤ 2 := by
  let Ideals := {J : Ideal // index J ≠ 0}
  have hcover : support ⊆ ⋃ J : Ideals, pieces J.val := by
    intro x hx
    obtain ⟨J, hJ, hxJ⟩ := hpoint x hx
    exact Set.mem_iUnion.2 ⟨⟨J, hJ⟩, hxJ⟩
  have hsum : ∑' J : Ideals, (index J.val : ℝ≥0∞)⁻¹ ^ (9*n) ≤ 2 := by
    apply le_trans (b := ∑' J : {J : Ideal // index J ≠ 0}, (index J.val : ℝ≥0∞)⁻¹ ^ m) _ hz
    apply ENNReal.tsum_le_tsum
    intro J
    apply pow_le_pow_right_of_le_one' _ hm.le
    exact ENNReal.inv_le_one.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 J.prop)
  exact ⟨hcover, hsum⟩
#print axioms sumFromFrame
#print axioms finiteIndex
end AdapterContracts
