import New.Reduction.Lattices.ColengthSelectedMinor
import New.UpperBound.Divisibility.MarkedHeckeTransferFullMark

/-!
# Separate valuation and colength costs for an exceptional prime

The exact colength expense and the finite-row valuation expense give
one budget for the original full-mark source module.
-/

namespace New.Data

open NumberField Finset Module Submodule

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)}

open scoped Classical in
/-- Aggregate the exact local colength costs before using the global
estimate by the stock loss. -/
theorem IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow_at_paidCost (hΛ : D.IsMarked Λ) :
    IsOntoUpToColength (V := D.SourceForm) (p : embValRing) D.integralSourceForms (D.collisionExponent p)
      ((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m)
      ((D.m * ∑ l ∈ Λ, ((12 : ℝ) * D.heckeScalingExponent l / (D.m * p) +
        (1 : ℝ) / (D.m ^ 2 * D.f) * D.collisionExponent p)) * finrank ℂ D.SourceForm) := by
  let cost (l : FinPlace D.E) : ℝ :=
    12 * D.heckeScalingExponent l / (D.m * p) + 1 / (D.m ^ 2 * D.f) * D.collisionExponent p
  let L := (List.replicate D.m Λ.attach.toList).flatten
  have h := IsOntoUpToColength.prod L fun l _ ↦ hΛ.isOntoUpToColength_scaledHeckeOperator
    (D.collisionExponent p) l.2
  change IsOntoUpToColength (V := D.SourceForm) _ _ _ _ ((D.m * ∑ l ∈ Λ, cost l) * finrank ℂ D.SourceForm)
  rw [← Λ.sum_attach, mul_assoc, sum_mul, ← sum_map_toList]
  simpa [L, cost, List.sum_flatten] using h

open scoped Pointwise in
/-- The original exceptional-prime witness has a common budget equal to
the larger of twice the colength cost and the improved gauge loss. -/
theorem IsFullMark.exists_colengthDvd_gaugeLe_compositeLift_finite_transfer (hΛ : D.IsFullMark Λ) :
    let cost : ℝ := D.m * ∑ l ∈ Λ, ((12 : ℝ) * D.heckeScalingExponent l / (D.m * p) +
      1 / (D.m ^ 2 * D.f) * D.collisionExponent p)
    let credit : ℝ := ∑ j ∈ range D.m,
      ↑(#Λ * (D.transferExponent p - (j + 1) * (D.f * D.ceilLogLifts p * D.t)))
    let budget := max (2 * cost) (2 * D.loss p - credit)
    let Y := (Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m
    let S := D.integralSourceForms.map Y ⊔ (p : embValRing) ^ D.collisionExponent p • D.integralSourceForms
    ∃ l : ℕ, budget ≤ 2 * D.loss p ∧ l ≤ cost * finrank ℂ D.SourceForm ∧
      l ≤ budget / 2 * finrank ℂ D.SourceForm ∧
      ColengthDvd (V := D.SourceForm) D.integralSourceForms S ((p : embValRing)^l) ∧
      ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ → p.Coprime ϑ.normQ →
        ∀ φ ∈ S, GaugeLe 1 ((p : ℝ) ^ (budget - D.gain p)) (compositeLift ϑ Ψ φ) := by
  let cost : ℝ := D.m * ∑ l ∈ Λ, ((12 : ℝ) * D.heckeScalingExponent l / (D.m * p) +
    1 / (D.m ^ 2 * D.f) * D.collisionExponent p)
  let credit : ℝ := ∑ j ∈ range D.m,
    ↑(#Λ * (D.transferExponent p - (j + 1) * (D.f * D.ceilLogLifts p * D.t)))
  let budget := max (2 * cost) (2 * D.loss p - credit)
  have hCost : cost ≤ D.loss p := hΛ.toIsMarked.mul_sum_heckeScalingExponent_le_loss
  have hCredit : 0 ≤ credit := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hBudget : budget ≤ 2 * D.loss p := max_le
    (mul_le_mul_of_nonneg_left hCost (by norm_num)) (sub_le_self _ hCredit)
  have hHalf : cost ≤ budget / 2 := by
    apply (le_div_iff₀ (by norm_num : 0 < (2 : ℝ))).2
    simpa only [mul_comm] using (le_max_left (2 * cost) (2 * D.loss p - credit))
  obtain ⟨_, l, hl, hIndex⟩ := hΛ.toIsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow_at_paidCost
  have hlBudget : (l : ℝ) ≤ budget / 2 * finrank ℂ D.SourceForm :=
    hl.trans (mul_le_mul_of_nonneg_right hHalf (Nat.cast_nonneg _))
  refine ⟨l, hBudget, hl, hlBudget, hIndex, fun ϑ Ψ hΨ hQ φ hφ ↦ ?_⟩
  refine (hΨ.gaugeLe_compositeLift_of_isFullMark_finite_transfer hQ hΛ hφ).rpow_mono ?_
  have hGauge : 2 * D.loss p - credit ≤ budget := le_max_right _ _
  change 2 * D.loss p - D.gain p - credit ≤ budget - D.gain p
  linarith

open scoped Pointwise in
/-- A faithful finite presentation of the original Hecke power gives
a selected original-column certificate for the same exceptional
source module and valuation. The coordinate map and its exact
intertwining are supplied as inputs. -/
theorem IsFullMark.exists_selectedMinor_and_gaugeLe_compositeLift_finite_transfer
    (hΛ : D.IsFullMark Λ) {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → embValRing) →ₗ[embValRing] D.SourceForm) (hf : Function.Injective f)
    (hRange : f.range = D.integralSourceForms) (A : Matrix I I embValRing)
    (hY : ((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) ∘ₗ f = f ∘ₗ A.mulVecLin) :
    let cost : ℝ := D.m * ∑ l ∈ Λ, ((12 : ℝ) * D.heckeScalingExponent l / (D.m * p) +
      1 / (D.m ^ 2 * D.f) * D.collisionExponent p)
    let credit : ℝ := ∑ j ∈ range D.m,
      ↑(#Λ * (D.transferExponent p - (j + 1) * (D.f * D.ceilLogLifts p * D.t)))
    let budget := max (2 * cost) (2 * D.loss p - credit)
    let Y := (Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m
    let S := D.integralSourceForms.map Y ⊔ (p : embValRing) ^ D.collisionExponent p • D.integralSourceForms
    ∃ l : ℕ, budget ≤ 2 * D.loss p ∧ l ≤ cost * finrank ℂ D.SourceForm ∧
      l ≤ budget / 2 * finrank ℂ D.SourceForm ∧
      (∃ s : I → I ⊕ I,
        ((colengthAugmentedMatrix A ((p : embValRing)^D.collisionExponent p)).submatrix id s).det ∣
          (p : embValRing)^l) ∧
      ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ → p.Coprime ϑ.normQ →
        ∀ φ ∈ S, GaugeLe 1 ((p : ℝ) ^ (budget - D.gain p)) (compositeLift ϑ Ψ φ) := by
  obtain ⟨l, hBudget, hl, hlBudget, hIndex, hGauge⟩ :=
    hΛ.exists_colengthDvd_gaugeLe_compositeLift_finite_transfer
  let Y : Module.End embValRing D.SourceForm := (Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m
  change Y ∘ₗ f = f ∘ₗ A.mulVecLin at hY
  have hWitness : ColengthDvd (V := D.SourceForm) f.range
      (f.range.map Y ⊔ (p : embValRing)^D.collisionExponent p • f.range) ((p : embValRing)^l) := by
    rw [hRange]
    exact hIndex
  have hMinor := (colengthDvd_intertwined_iff_exists_selected_minor (M := D.SourceForm) A f hf Y hY
    ((p : embValRing)^D.collisionExponent p) ((p : embValRing)^l)).1 hWitness
  exact ⟨l, hBudget, hl, hlBudget, hMinor, hGauge⟩

end New.Data
