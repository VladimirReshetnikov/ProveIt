import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticCharacterReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalApproximantDiskBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorContour

/-!
# One-sided line selection for the literal quadratic character

The same Taylor disk and local constants as in the quartic contour
supply the three movable edges once a split approximant has paid the
report's value tolerance on that disk.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticContourInputs

open MeasureTheory Metric Set
open scoped Interval BigOperators
open OneSidedSplitPolynomial OneSidedLocalMajorant
open OneSidedLeftMesh (abscissa abscissa_mem meshDivisions safetyRadius)
open OneSidedHorizontalMesh (height horizontalDivisions)
open OneSidedHorizontalContour (select_horizontal_phi_from_disks)
open QuarticTaylorContour (bins bottom weight)
open QuarticTaylorApproximation (anchor innerRadius left_disk_mem_inner_disk)
open QuadraticCharacterReading (character character_ne_principal)

private theorem bin_height (v : ℕ × Bool) : |bottom v+1/2| ≤ (v.1 : ℝ)+1/2 := by
  have hv : (0 : ℝ) ≤ v.1 := Nat.cast_nonneg _
  unfold bottom
  split <;> exact abs_le.2 ⟨by linarith,by linarith⟩

private theorem weight_nonneg (H j : ℕ) : 0 ≤ weight H j := by
  unfold weight
  split
  · norm_num
  · split <;> positivity

/-- The original left, top and bottom lines follow from the disk inputs
with the explicit pole coefficient included in the contour integrand. -/
theorem select_lines_from_disk_inputs {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (α : ι → ℂ) (leading δ : ℂ) (p J H Y : ℕ)
    (hp : 0 < p) (hJ : 1 ≤ J) (hδ : ‖δ‖ ≤ 1)
    (hInputs : ∀ j ≤ J, ∀ c : ℂ, c.re = 2 → |c.im| ≤ (j : ℝ)+1/2 →
      (∀ z ∈ sphere c (63/32), ‖(splitPolynomial s α leading).eval z‖ ≤ 200*(p : ℝ)*(j+8)^2) ∧
        (1/8 : ℝ) ≤ ‖(splitPolynomial s α leading).eval c‖) :
    let d := fun j : ℕ => Real.log (1600*(p : ℝ)*(j+8)^2)
    let N := meshDivisions s.card J Y
    let M := horizontalDivisions s.card
    ∃ a ≤ N, ∃ b ≤ M,
      let c := abscissa N a
      let T := height J M b
      c ∈ Icc (1/4) (3/8) ∧ T ∈ Icc (J : ℝ) (J+1) ∧
      (∀ i ∈ s, safetyRadius s.card < |c-(α i).re|) ∧
      (∀ i ∈ s, safetyRadius s.card < |T-(α i).im| ∧ safetyRadius s.card < |-T-(α i).im|) ∧
      (∑ v ∈ bins J, weight H v.1*(∫ t in bottom v..(bottom v+1),
        ‖phi s α leading δ ⟨c,t⟩‖)) ≤ 2800*(∑ v ∈ bins J, weight H v.1*d v.1) ∧
      (∫ x : ℝ in (1/4)..2, ‖phi s α leading δ ⟨x,T⟩‖)+
        (∫ x : ℝ in (1/4)..2, ‖phi s α leading δ ⟨x,-T⟩‖) ≤ 7200*d J := by
  dsimp only
  let center := fun v : ℕ × Bool => (⟨2,bottom v+1/2⟩ : ℂ)
  let top : ℂ := ⟨2,(J : ℝ)+1/2⟩
  let bot : ℂ := ⟨2,-((J : ℝ)+1/2)⟩
  have hleftInputs (v : ℕ × Bool) (hv : v ∈ bins J) :=
    hInputs v.1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hv).1))
      (center v) rfl (bin_height v)
  obtain ⟨a,ha,hleft,hleftCost⟩ := OneSidedRadiusChoice.select_weighted_phi_from_disks
    s (bins J) α leading δ p J Y hp hδ bottom (fun v => weight H v.1) Prod.fst center
    (fun v _ => weight_nonneg H v.1) (by simp [center]) (by simp [center])
    (fun v hv => (hleftInputs v hv).1) (fun v hv => (hleftInputs v hv).2)
  have htopHeight : |top.im| ≤ (J : ℝ)+1/2 := by
    change |(J : ℝ)+1/2| ≤ (J : ℝ)+1/2
    rw [abs_of_nonneg (by positivity)]
  have hbotHeight : |bot.im| ≤ (J : ℝ)+1/2 := by
    change |-((J : ℝ)+1/2)| ≤ (J : ℝ)+1/2
    rw [abs_neg,abs_of_nonneg (by positivity)]
  have htop := hInputs J le_rfl top rfl htopHeight
  have hbot := hInputs J le_rfl bot rfl hbotHeight
  obtain ⟨b,hb,hT,hhoriz,hhorizCost⟩ :=
    select_horizontal_phi_from_disks s α leading δ p J hp hJ hδ
      top bot rfl rfl rfl rfl htop.1 hbot.1 htop.2 hbot.2
  exact ⟨a,ha,b,hb,abscissa_mem (by unfold meshDivisions; positivity) ha,hT,hleft,hhoriz,hleftCost,hhorizCost⟩

/-- The original finite mesh and budgets select the left, top, and bottom
lines for the literal quadratic character. The input is a single split
polynomial with the report's value tolerance on the original inner disk. -/
theorem select_quadratic_lines {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (α : ι → ℂ) (leading : ℂ) (p J H Y : ℕ)
    (hp : Nat.Prime p) (hp₂ : p ≠ 2) (hJ : 1 ≤ J)
    (hApprox : letI : NeZero p := ⟨hp.ne_zero⟩
      ∀ z : ℂ, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
        ‖(splitPolynomial s α leading).eval z-(character p hp).LFunction z‖ ≤ 1/8) :
    let d := fun j : ℕ => Real.log (1600*(p : ℝ)*(j+8)^2)
    let N := meshDivisions s.card J Y
    let M := horizontalDivisions s.card
    ∃ a ≤ N, ∃ b ≤ M,
      let c := abscissa N a
      let T := height J M b
      c ∈ Icc (1/4) (3/8) ∧ T ∈ Icc (J : ℝ) (J+1) ∧
      (∀ i ∈ s, safetyRadius s.card < |c-(α i).re|) ∧
      (∀ i ∈ s, safetyRadius s.card < |T-(α i).im| ∧ safetyRadius s.card < |-T-(α i).im|) ∧
      (∑ v ∈ bins J, weight H v.1*(∫ t in bottom v..(bottom v+1),
        ‖phi s α leading 0 ⟨c,t⟩‖)) ≤ 2800*(∑ v ∈ bins J, weight H v.1*d v.1) ∧
      (∫ x : ℝ in (1/4)..2, ‖phi s α leading 0 ⟨x,T⟩‖)+
        (∫ x : ℝ in (1/4)..2, ‖phi s α leading 0 ⟨x,-T⟩‖) ≤ 7200*d J := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let χ := character p hp
  have hχ : χ ≠ 1 := character_ne_principal p hp hp₂
  refine select_lines_from_disk_inputs s α leading 0 p J H Y hp.pos hJ (by simp) ?_
  intro j hj c hcre hcim
  refine NonprincipalApproximantDiskBounds.approximant_disk_inputs χ hχ j
    (splitPolynomial s α leading) c hcre hcim ?_
  intro z hz
  have hj' : (j : ℝ) ≤ J := by exact_mod_cast hj
  exact hApprox z (left_disk_mem_inner_disk J hcre (hcim.trans (by linarith)) hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticContourInputs
