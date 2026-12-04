import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticContinuedReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalApproximantDiskBounds

/-!
# Disk norm inputs for the one-sided quartic approximant

The mean-zero Abel tail gives the sphere bound on the original disks.
On the line of real part two, a direct telescoping absolute bound on
the Dirichlet terms gives the center margin uniformly in the height.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticApproximantDiskBounds

open Filter Metric Set MeasureTheory
open scoped BigOperators Topology Interval
open OneSidedSplitPolynomial OneSidedRadiusChoice OneSidedLeftMesh OneSidedLocalMajorant
open QuarticCharacterReading (character)
open ComplexQuarticTableReading (character_ne_principal)

/-- Uniform magnitude from one whole period and the checked mean-zero Abel tail. -/
theorem norm_on_positive_half_plane {m : ℕ} (hm : Nat.Prime (4*m+1))
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : δ ≤ z.re) {B : ℝ} (hzB : ‖z‖ ≤ B) :
    ‖(character m hm).LFunction z‖ ≤ (4*m+1 : ℕ)*(1+B/δ) := by
  letI : NeZero (4*m+1) := ⟨hm.ne_zero⟩
  exact NonprincipalApproximantDiskBounds.norm_on_positive_half_plane (character m hm)
    (character_ne_principal m hm) hδ hz hzB

theorem norm_on_positive_disk {m : ℕ} (hm : Nat.Prime (4*m+1))
    {z : ℂ} (hz : 1/32 ≤ z.re) {B : ℝ} (hzB : ‖z‖ ≤ B) :
    ‖(character m hm).LFunction z‖ ≤ (4*m+1 : ℕ)*(1+32*B) := by
  letI : NeZero (4*m+1) := ⟨hm.ne_zero⟩
  exact NonprincipalApproximantDiskBounds.norm_on_positive_disk (character m hm)
    (character_ne_principal m hm) hz hzB

/-- On the exact center line, the first coefficient dominates the
complete remaining Dirichlet series by at least one quarter. -/
theorem norm_at_two {m : ℕ} (hm : Nat.Prime (4*m+1)) {z : ℂ} (hz : z.re = 2) :
    1/4 ≤ ‖(character m hm).LFunction z‖ := by
  letI : NeZero (4*m+1) := ⟨hm.ne_zero⟩
  exact NonprincipalApproximantDiskBounds.norm_at_two (character m hm)
    (character_ne_principal m hm) hz

/-- The two original disk inputs follow from the actual quartic function
and the value error of the presented approximant. -/
theorem approximant_disk_inputs (m j : ℕ) (hm : Nat.Prime (4*m+1)) (P : Polynomial ℂ)
    (c : ℂ) (hc : c.re = 2) (hc' : |c.im| ≤ (j : ℝ)+1/2)
    (hApprox : ∀ z ∈ closedBall c (63/32), ‖P.eval z-(character m hm).LFunction z‖ ≤ 1/8) :
    (∀ z ∈ sphere c (63/32), ‖P.eval z‖ ≤ 200*(4*m+1 : ℕ)*(j+8)^2) ∧
      (1/8 : ℝ) ≤ ‖P.eval c‖ := by
  letI : NeZero (4*m+1) := ⟨hm.ne_zero⟩
  exact NonprincipalApproximantDiskBounds.approximant_disk_inputs (character m hm)
    (character_ne_principal m hm) j P c hc hc' hApprox

/-- The actual quartic left-line bound from one presented split approximant
whose value error is paid on all the original disks. The radius choices,
local bounds, and rational abscissa are discharged by the previous receivers. -/
theorem select_weighted_phi_of_quartic_approximation {ι β : Type*} [DecidableEq ι]
    (s : Finset ι) (bins : Finset β) (α : ι → ℂ) (leading : ℂ)
    (m J Y : ℕ) (hm : Nat.Prime (4*m+1))
    (bottom weight : β → ℝ) (index : β → ℕ) (center : β → ℂ)
    (hw : ∀ b ∈ bins, 0 ≤ weight b)
    (hcre : ∀ b ∈ bins, (center b).re = 2)
    (hcim : ∀ b ∈ bins, (center b).im = bottom b+1/2)
    (hheight : ∀ b ∈ bins, |(center b).im| ≤ (index b : ℝ)+1/2)
    (hApprox : ∀ b ∈ bins, ∀ z ∈ closedBall (center b) (63/32),
      ‖(splitPolynomial s α leading).eval z-(character m hm).LFunction z‖ ≤ 1/8) :
    let N := meshDivisions s.card J Y
    ∃ i ≤ N, (∀ j ∈ s, safetyRadius s.card < |abscissa N i-(α j).re|) ∧
      (∑ b ∈ bins, weight b*(∫ t in bottom b..(bottom b+1),
        ‖phi s α leading 0 ⟨abscissa N i,t⟩‖)) ≤
          2800*(∑ b ∈ bins, weight b*Real.log (1600*((4*m+1 : ℕ) : ℝ)*(index b+8)^2)) := by
  letI : NeZero (4*m+1) := ⟨hm.ne_zero⟩
  exact NonprincipalApproximantDiskBounds.select_weighted_phi_of_nonprincipal_approximation
    s bins α leading (character m hm) (character_ne_principal m hm) J Y
    bottom weight index center hw hcre hcim hheight hApprox

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticApproximantDiskBounds
