import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedRectanglePole
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedSquareWinding
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedLocalMajorant

/-!
# Signed contour identity for a split polynomial

The numerator's removable difference quotient integrates to zero. The
remaining simple pole either contributes itself times the normalized
square integral or lies outside and contributes zero. The final sum is
indexed by factor occurrences, so coincident roots keep their multiplicity.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedRectangleResidues

open Classical Complex Set MeasureTheory
open OneSidedRectangleIntegral OneSidedRectanglePole OneSidedSquareWinding
open OneSidedSplitPolynomial
open OneSidedLocalMajorant (phi)
open scoped Interval BigOperators

private theorem inverse_continuousOn_boundary {a b c d : ℝ} {p : ℂ}
    (hp : p ∉ boundary a b c d) : ContinuousOn (fun z : ℂ => (z-p)⁻¹) (boundary a b c d) := by
  refine (continuous_id.sub continuous_const).continuousOn.inv₀ ?_
  intro z hz
  have hne : z ≠ p := fun he => hp (he ▸ hz)
  exact sub_ne_zero.mpr hne

/-- The residue contribution of one original root, with no boundary poles. -/
theorem weighted_pole {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {K : ℂ → ℂ} {U : Set ℂ} (hu : IsOpen U) (hbox : region a b c d ⊆ U)
    (hK : DifferentiableOn ℂ K U) (p : ℂ) (hp : p ∉ boundary a b c d) :
    rectIntegral (fun z => K z * (z-p)⁻¹) a b c d =
      if p ∈ region a b c d then (2 : ℂ)*Real.pi*I*K p else 0 := by
  classical
  by_cases hr : p ∈ region a b c d
  · rw [if_pos hr]
    have hsDiff := (Complex.differentiableOn_dslope (hu.mem_nhds (hbox hr))).2 hK
    have hs0 := rectIntegral_eq_zero hab hcd (hsDiff.mono hbox)
    have hout := (interior_pole_eq_unit_square (interior_of_mem_of_not_boundary hr hp)).trans
      unit_square_inv_integral
    have hEq : EqOn (fun z => K z * (z-p)⁻¹)
        (fun z => dslope K p z + K p*(z-p)⁻¹) (boundary a b c d) := by
      intro z hz
      have hne : z ≠ p := fun he => hp (he ▸ hz)
      dsimp only
      rw [dslope_of_ne K hne, slope_def_field, div_eq_mul_inv]
      ring
    have hbd : boundary a b c d ⊆ U := (boundary_subset hab hcd).trans hbox
    have hsd := edgesIntegrable_of_continuousOn_boundary hab hcd (hsDiff.continuousOn.mono hbd)
    have hpc : EdgesIntegrable (fun z => K p*(z-p)⁻¹) a b c d :=
      edgesIntegrable_of_continuousOn_boundary hab hcd
        (continuousOn_const.mul (inverse_continuousOn_boundary hp))
    rw [rectIntegral_congr hab hcd hEq, rectIntegral_add hsd hpc, hs0, zero_add,
      rectIntegral_const_mul, hout]
    ring
  · rw [if_neg hr]
    apply rectIntegral_eq_zero hab hcd
    intro z hz
    have hne : z-p ≠ 0 := sub_ne_zero.mpr fun he => hr (he ▸ hz)
    exact ((hK z (hbox hz)).mono hbox).mul ((differentiableWithinAt_id.sub_const p).inv hne)

/-- The index set of crossed factors. A repeated root survives once per occurrence. -/
noncomputable def crossed {ι : Type*} (s : Finset ι) (α : ι → ℂ) (a b c d : ℝ) : Finset ι :=
  open Classical in s.filter (fun i => α i ∈ region a b c d)

private theorem factor_ne_on_boundary {ι : Type*} (s : Finset ι) (α : ι → ℂ) (leading : ℂ)
    {a b c d : ℝ}
    (hP : ∀ z ∈ boundary a b c d, (splitPolynomial s α leading).eval z ≠ 0)
    (i : ι) (hi : i ∈ s) : α i ∉ boundary a b c d := by
  intro hp
  apply hP (α i) hp
  rw [eval_splitPolynomial]
  have hzero : (∏ j ∈ s, (α i-α j)) = 0 := Finset.prod_eq_zero hi (sub_self _)
  rw [hzero, MulZeroClass.mul_zero]

/-- The signed identity for the nonprincipal factor. Every repeated
root enters through its own index in the actual finite list. -/
theorem split_weighted_residues {ι : Type*} (s : Finset ι) (α : ι → ℂ) (leading : ℂ)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {K : ℂ → ℂ} {U : Set ℂ} (hu : IsOpen U) (hbox : region a b c d ⊆ U)
    (hK : DifferentiableOn ℂ K U)
    (hP : ∀ z ∈ boundary a b c d, (splitPolynomial s α leading).eval z ≠ 0) :
    rectIntegral (fun z => phi s α leading 0 z*K z) a b c d =
      -((2 : ℂ)*Real.pi*I)*(∑ i ∈ crossed s α a b c d, K (α i)) := by
  classical
  have hl : leading ≠ 0 := by
    intro h
    have hh : (⟨a,c⟩ : ℂ) ∈ boundary a b c d := by
      simp [boundary, mem_reProdIm, hab]
    exact hP _ hh (by rw [eval_splitPolynomial, h, MulZeroClass.zero_mul])
  have hp (i : ι) (hi : i ∈ s) := factor_ne_on_boundary s α leading hP i hi
  have heq : EqOn (fun z => phi s α leading 0 z*K z)
      (fun z => -(∑ i ∈ s, K z*(z-α i)⁻¹)) (boundary a b c d) := by
    intro z hz
    have hn (i : ι) (hi : i ∈ s) : z ≠ α i := fun eq => hp i hi (eq ▸ hz)
    dsimp only
    rw [phi, split_logDeriv _ _ _ _ hl hn, zero_div, add_zero, neg_mul, Finset.sum_mul]
    simp only [mul_comm (K z)]
  have hI (i : ι) (hi : i ∈ s) : EdgesIntegrable (fun z => K z*(z-α i)⁻¹) a b c d := by
    apply edgesIntegrable_of_continuousOn_boundary hab hcd
    exact (hK.continuousOn.mono ((boundary_subset hab hcd).trans hbox)).mul
      (inverse_continuousOn_boundary (hp i hi))
  rw [rectIntegral_congr hab hcd heq, rectIntegral_neg, rectIntegral_sum s _ hI]
  have hsum : (∑ i ∈ s, rectIntegral (fun z => K z*(z-α i)⁻¹) a b c d) =
      ∑ i ∈ s, if α i ∈ region a b c d then (2 : ℂ)*Real.pi*I*K (α i) else 0 := by
    exact Finset.sum_congr rfl fun i hi => weighted_pole hab hcd hu hbox hK (α i) (hp i hi)
  rw [hsum, ← Finset.sum_filter]
  simp only [crossed, ← Finset.mul_sum, neg_mul]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedRectangleResidues
