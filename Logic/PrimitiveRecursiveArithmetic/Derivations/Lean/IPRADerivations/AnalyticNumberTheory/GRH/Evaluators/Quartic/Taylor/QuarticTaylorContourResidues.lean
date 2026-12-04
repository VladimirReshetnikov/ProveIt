import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedRectangleResidues
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.OneSidedHorizontalError
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorContour
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The signed contour identity on the selected quartic rectangle

Use the report's smoothing kernel and the exact ordinary-complex reading
of the computed Gaussian rational split. The occurrence indices on the
right are the indices of the translated factors in the actual table.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorContourResidues

open_ipra
open Complex Set
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open QuarticTaylorDiskProgram (reportRoots leading)
open QuarticTaylorReturnedFactors (reportPolynomial)
open QuarticTaylorRightScan (precision)
open QuarticTaylorContour (report_contour)
open ComplexQuarticBoxCover (GridCertified)
open OneSidedRectangleIntegral (rectIntegral region boundary)
open OneSidedRectangleResidues (crossed split_weighted_residues)
open OneSidedHorizontalError (smoothingKernel)
open OneSidedLeftMesh (abscissa meshDivisions)
open OneSidedHorizontalMesh (height horizontalDivisions)
open OneSidedLocalMajorant (phi)
open scoped BigOperators

/-- The original kernel is holomorphic to the right of both denominator poles. -/
theorem smoothingKernel_right (y Y h : ℝ) (hy : 0 < y) (hY : 0 < Y) (hh : 0 < h) :
    DifferentiableOn ℂ (smoothingKernel y Y h) {z : ℂ | 0 < z.re} := by
  have hpow (x : ℝ) (hx : 0 < x) : Differentiable ℂ (fun z : ℂ => (x : ℂ)^(z+1)) :=
    (differentiable_id.add_const (1 : ℂ)).const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))
  intro z hz
  change 0 < z.re at hz
  have hz₀ : z ≠ 0 := by
    intro he
    rw [he, zero_re] at hz
    exact (_root_.lt_irrefl (0 : ℝ)) hz
  have hz₁ : z+1 ≠ 0 := by
    intro he
    have hRe : z.re+1 = 0 := by simpa only [add_re,one_re,zero_re] using congrArg Complex.re he
    linarith
  have hden : Differentiable ℂ (fun w : ℂ => (h : ℂ)*w*(w+1)) :=
    ((differentiable_const (h : ℂ)).mul differentiable_id).mul
      (differentiable_id.add_const (1 : ℂ))
  exact (((hpow Y hY).sub (hpow y hy)) z).div (hden z)
    (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hh.ne') hz₀) hz₁) |>.differentiableWithinAt

variable {n : ℕ}

/-- The kernel residue identity on the report rectangle applies to any
split whose polynomial is nonzero along the selected edges. -/
theorem split_report_signed_residues {ι : Type*} (ids : Finset ι) (α : ι → ℂ) (lead : ℂ)
    {σ T y Y h : ℝ} (hσ : σ ∈ Icc (1/4 : ℝ) (3/8)) (hT : 0 ≤ T)
    (hy : 0 < y) (hY : 0 < Y) (hh : 0 < h)
    (hleft : ∀ t : ℝ, (OneSidedSplitPolynomial.splitPolynomial ids α lead).eval ⟨σ,t⟩ ≠ 0)
    (hhoriz : ∀ x : ℝ, (OneSidedSplitPolynomial.splitPolynomial ids α lead).eval ⟨x,T⟩ ≠ 0 ∧
      (OneSidedSplitPolynomial.splitPolynomial ids α lead).eval ⟨x,-T⟩ ≠ 0)
    (hright : ∀ t : ℝ, |t| ≤ T →
      (OneSidedSplitPolynomial.splitPolynomial ids α lead).eval ⟨2,t⟩ ≠ 0) :
    let K := smoothingKernel y Y h
    rectIntegral (fun z => phi ids α lead 0 z*K z) σ 2 (-T) T =
      -((2 : ℂ)*Real.pi*I)*(∑ i ∈ crossed ids α σ 2 (-T) T, K (α i)) := by
  let K := smoothingKernel y Y h
  have hbox : region σ 2 (-T) T ⊆ {z : ℂ | 0 < z.re} := by
    intro z hz
    have hz₁ : σ ≤ z.re := ((mem_reProdIm.1 hz).1).1
    change 0 < z.re
    linarith [hσ.1]
  have hσ₂ : σ ≤ 2 := by linarith [hσ.2]
  have hT₂ : -T ≤ T := by linarith
  refine split_weighted_residues ids α lead hσ₂ hT₂
    (isOpen_lt continuous_const continuous_re) hbox (smoothingKernel_right y Y h hy hY hh) ?_
  intro z hz
  simp only [boundary,mem_union,mem_reProdIm,mem_insert_iff,mem_singleton_iff] at hz
  have he : (⟨z.re,z.im⟩ : ℂ) = z := Complex.ext rfl rfl
  rw [← he]
  rcases hz with ⟨_, hbot | htop⟩ | ⟨hL | hR, him⟩
  · rw [hbot]
    exact (hhoriz z.re).2
  · rw [htop]
    exact (hhoriz z.re).1
  · rw [hL]
    exact hleft z.im
  · rw [hR]
    exact hright z.im (abs_le.2 him)

/-- The contour identity holds for the actual split at the given selected
edges. The right-edge margin from the grid check pays for nonvanishing. -/
theorem report_signed_residues (m J k : PTm n) (e : Fin n → ℕ) {σ T y Y h : ℝ}
    (hσ : σ ∈ Icc (1/4 : ℝ) (3/8)) (hT : 0 ≤ T)
    (hy : 0 < y) (hY : 0 < Y) (hh : 0 < h)
    (hleft : ∀ t : ℝ, (reportPolynomial m J k e).eval ⟨σ,t⟩ ≠ 0)
    (hhoriz : ∀ x : ℝ, (reportPolynomial m J k e).eval ⟨x,T⟩ ≠ 0 ∧
      (reportPolynomial m J k e).eval ⟨x,-T⟩ ≠ 0)
    (hright : ∀ t : ℝ, |t| ≤ T → (reportPolynomial m J k e).eval ⟨2,t⟩ ≠ 0) :
    let R := reportRoots m J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e
    let lead := readGaussian (leading m J k) e
    let K := smoothingKernel y Y h
    rectIntegral (fun z => phi ids α lead 0 z*K z) σ 2 (-T) T =
      -((2 : ℂ)*Real.pi*I)*(∑ i ∈ crossed ids α σ 2 (-T) T, K (α i)) :=
  split_report_signed_residues _ _ _ hσ hT hy hY hh hleft hhoriz hright

/-- The same finite mesh indices supplied by the contour theorem also
supply the signed kernel identity, under the original finite grid guard. -/
theorem select_report_signed_residues
    (m J L rightHeight D s : PTm n) (e : Fin n → ℕ) (H Y₀ : ℕ) {y Y h : ℝ}
    (hy : 0 < y) (hY : 0 < Y) (hh : 0 < h)
    (hm : Nat.Prime (4*termValue m e+1)) (hL : 0 < termValue L e)
    (hD : 0 < termValue D e) (hJ : 1 ≤ termValue J e)
    (hlo : termValue J e+1 ≤ termValue rightHeight e)
    (hhi : termValue rightHeight e ≤ termValue J e+8)
    {stages radii}
    (hc : GridCertified (termValue m e) (termValue L e) (termValue rightHeight e)
      (termValue D e) stages radii) :
    let k := precision m J D s
    let R := reportRoots m J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e
    let lead := readGaussian (leading m J k) e
    let K := smoothingKernel y Y h
    let N := meshDivisions ids.card (termValue J e) Y₀
    let M := horizontalDivisions ids.card
    ∃ a ≤ N, ∃ b ≤ M,
      let σ := abscissa N a
      let T := height (termValue J e) M b
      σ ∈ Icc (1/4 : ℝ) (3/8) ∧ T ∈ Icc (termValue J e : ℝ) ((termValue J e : ℝ)+1) ∧
      rectIntegral (fun z => phi ids α lead 0 z*K z) σ 2 (-T) T =
        -((2 : ℂ)*Real.pi*I)*(∑ i ∈ crossed ids α σ 2 (-T) T, K (α i)) := by
  obtain ⟨a,ha,b,hb,hσ,hT,_,_,hleft,hhoriz,hright,_,_,_⟩ :=
    report_contour m J L rightHeight D s e H Y₀ hm hL hD hJ hlo hhi hc
  refine ⟨a,ha,b,hb,hσ,hT,report_signed_residues m J _ e hσ ?_ hy hY hh hleft hhoriz ?_⟩
  · exact (Nat.cast_nonneg (α := ℝ) (termValue J e)).trans hT.1
  · intro t ht he
    have hmgn := (hright t ht).1
    rw [he,norm_zero] at hmgn
    have hD' : 0 < (termValue D e : ℝ) := by exact_mod_cast hD
    exact (not_le_of_gt (one_div_pos.2 (mul_pos (by norm_num) hD'))) hmgn

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorContourResidues
