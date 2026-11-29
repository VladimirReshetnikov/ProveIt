import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Ring

/-! Quantitative summation of one-gauge shell bounds. The hypotheses are on
the two available bounds for an individual piece. No disjointness or
measurability assumption on the pieces is needed. -/

open MeasureTheory Set
open scoped ENNReal

namespace WeightedShells

/-- Spend part of an exponent on the cost of the gauge and its summation weight. -/
theorem pay {g e H L : ℝ≥0∞} {v r a b d s : ℕ}
    (hg : g ≤ 1) (hge : g ≤ e) (hH₀ : H ≠ 0) (hHtop : H ≠ ⊤)
    (hcost : g ^ a * H ≤ L ^ b) (hv : r + a * (d + s) ≤ v) :
    g ^ v * H ^ d ≤ e ^ r * L ^ (b * (d + s)) * H⁻¹ ^ s := by
  have hsmall : g ^ v ≤ g ^ (r + a * (d + s)) :=
    pow_le_pow_right_of_le_one' hg hv
  have hone : H ^ s * H⁻¹ ^ s = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel hH₀ hHtop, one_pow]
  calc
    g ^ v * H ^ d ≤ g ^ (r + a * (d + s)) * H ^ d := by gcongr
    _ = g ^ r * (g ^ a * H) ^ (d + s) * H⁻¹ ^ s := by
      rw [pow_add, pow_mul, mul_pow, pow_add H]
      simp only [mul_assoc, hone, mul_one]
    _ ≤ e ^ r * (L ^ b) ^ (d + s) * H⁻¹ ^ s := by gcongr
    _ = e ^ r * L ^ (b * (d + s)) * H⁻¹ ^ s := by rw [pow_mul]

/-- On a piece of height H, interpolate the uniform gain and the deep-vector
gain. The source's strict threshold is imposed only when the deep bound is used. -/
theorem piece {M C e H L : ℝ≥0∞} {v r a b d s : ℕ}
    (he : e ≤ 1) (hH₀ : H ≠ 0) (hHtop : H ≠ ⊤) (ha : a ≠ 0)
    (hv : r + a * (d + s) ≤ v)
    (base : M ≤ C * e ^ v * H ^ d)
    (deep : ∀ t : ℝ≥0∞, t < 1 → L ^ b ≤ t ^ a * H → M ≤ C * t ^ v * H ^ d) :
    M ≤ C * e ^ r * L ^ (b * (d + s)) * H⁻¹ ^ s := by
  let t := (L ^ b * H⁻¹) ^ ((a : ℝ)⁻¹)
  have ht : t ^ a * H = L ^ b := by
    dsimp [t]
    rw [ENNReal.rpow_inv_natCast_pow ha, mul_assoc, ENNReal.inv_mul_cancel hH₀ hHtop, mul_one]
  let g := min e t
  have hlocal : M ≤ C * g ^ v * H ^ d := by
    rcases le_or_gt e t with h | h
    · simpa [g, min_eq_left h] using base
    · simpa [g, min_eq_right h.le] using deep t (h.trans_le he) ht.ge
  have hg : g ≤ e := min_le_left _ _
  have hgt : g ≤ t := min_le_right _ _
  have cost : g ^ a * H ≤ L ^ b := by
    rw [← ht]
    gcongr
  calc
    M ≤ C * (g ^ v * H ^ d) := by simpa only [mul_assoc] using hlocal
    _ ≤ C * (e ^ r * L ^ (b * (d + s)) * H⁻¹ ^ s) :=
      mul_le_mul_right (pay (hg.trans he) hg hH₀ hHtop cost hv) C
    _ = _ := by ac_rfl

/-- The ideal indices can form an arbitrary type. A finite total weight
and positive individual weights give precisely the countability needed for
the set integral. Constants and the integral are allowed to be infinite. -/
theorem cover {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} {S : ι → Set α} {w : ι → ℝ≥0∞} {h C Z : ℝ≥0∞}
    (hw : ∀ i, w i ≠ 0) (hZ : Z ≠ ⊤) (hweight : ∑' i, w i ≤ Z)
    (hs : f.support ⊆ ⋃ i, S i)
    (hlocal : ∀ i, h * ∫⁻ x in S i, f x ∂μ ≤ C * w i) :
    h * ∫⁻ x, f x ∂μ ≤ C * Z := by
  have hfull : w.support = Set.univ := Set.eq_univ_of_forall hw
  have hcount := Summable.countable_support_ennreal (lt_of_le_of_lt hweight hZ.lt_top).ne
  rw [hfull] at hcount
  let : Countable ι := Set.countable_univ_iff.mp hcount
  calc
    h * ∫⁻ x, f x ∂μ = h * ∫⁻ x in ⋃ i, S i, f x ∂μ := by
      rw [setLIntegral_eq_of_support_subset hs]
    _ ≤ ∑' i, h * ∫⁻ x in S i, f x ∂μ := by
      rw [ENNReal.tsum_mul_left]
      gcongr
      exact lintegral_iUnion_le S f
    _ ≤ ∑' i, C * w i := ENNReal.tsum_le_tsum hlocal
    _ ≤ C * Z := by rw [ENNReal.tsum_mul_left]; gcongr

end WeightedShells

#print axioms WeightedShells.pay
#print axioms WeightedShells.piece
#print axioms WeightedShells.cover
