import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedUnsmoothing
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorContourResidues
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The exact principal correction on the one-sided contour

The removable regularization of the possibly imprimitive principal L
function adds a reciprocal logarithmic derivative at one. Its signed
contour contribution has positive sign and its kernel value is the
linear main term averaged over the smoothing interval.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedPrincipalPole

open Complex MeasureTheory Set DirichletCharacter
open OneSidedPerronInversion (eulerPoint eulerPoint_re)
open OneSidedRectangleIntegral
open OneSidedRectangleResidues (crossed weighted_pole split_weighted_residues)
open OneSidedSplitPolynomial (splitPolynomial)
open OneSidedLocalMajorant (phi)
open OneSidedHorizontalError (smoothingKernel)
open QuarticTaylorContourResidues (smoothingKernel_right)
open OneSidedPrimeAverage (finitePrimePowerStep euler_smoothed_stepAverage_exact)
open OneSidedUnsmoothing (unsmoothing_bound)
open scoped BigOperators Interval

/-- The identity holds away from the pole and the zeros of the original L function. -/
theorem logDeriv_principal_correction (q : ℕ) [NeZero q] {z : ℂ}
    (hz : z ≠ 1) (hL : LFunctionTrivChar q z ≠ 0) :
    -deriv (LFunctionTrivChar₁ q) z / LFunctionTrivChar₁ q z + 1/(z-1) =
      -deriv (LFunctionTrivChar q) z / LFunctionTrivChar q z := by
  rw [deriv_LFunctionTrivChar₁_apply_of_ne_one q hz, LFunctionTrivChar₁, Function.update_of_ne hz]
  field_simp [sub_ne_zero.mpr hz,hL]
  ring

/-- The correction on the whole Euler line, for every principal modulus. -/
theorem logDeriv_principal_euler_line (q : ℕ) [NeZero q] (t : ℝ) :
    -deriv (LFunctionTrivChar₁ q) (eulerPoint t) / LFunctionTrivChar₁ q (eulerPoint t) +
      1/(eulerPoint t-1) =
      -deriv (LFunctionTrivChar q) (eulerPoint t) / LFunctionTrivChar q (eulerPoint t) := by
  have hz : eulerPoint t ≠ 1 := by
    intro he
    have h := congrArg Complex.re he
    norm_num at h
  exact logDeriv_principal_correction q hz
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (Or.inr hz) (by simp [eulerPoint_re]))

/-- The same principal integrand with its regularized derivative reads
back to the exact smoothed prime-power average. -/
theorem principal_euler_smoothed_average (q : ℕ) [NeZero q] (y Y : ℕ)
    (hy : 0 < y) (hyY : y ≤ Y) {h : ℝ} (hh : 0 < h) :
    let F := LFunctionTrivChar₁ q
    (∫ t : ℝ, smoothingKernel y Y h (eulerPoint t)*
      (-deriv F (eulerPoint t)/F (eulerPoint t)+1/(eulerPoint t-1)))/
      ((2*Real.pi : ℝ) : ℂ) =
        (∫ v : ℝ in (y : ℝ)..(Y : ℝ), finitePrimePowerStep (1 : DirichletCharacter ℂ q) Y v)/(h : ℂ) := by
  simp_rw [logDeriv_principal_euler_line q]
  exact euler_smoothed_stepAverage_exact (1 : DirichletCharacter ℂ q) y Y hy hyY hh

/-- The kernel at the principal pole is the interval average of the linear main term. -/
theorem smoothingKernel_at_one (y h : ℝ) (hh : 0 < h) :
    smoothingKernel y (y+h) h 1 = (y+h/2 : ℝ) := by
  have hreal : ((y+h)^2-y^2)/(h*2) = y+h/2 := by
    field_simp [hh.ne']
    ring
  unfold smoothingKernel
  simp only [MulOneClass.mul_one, one_add_one_eq_two]
  exact_mod_cast hreal

private theorem continuous_phi_zero_on_boundary {ι : Type*}
    (s : Finset ι) (α : ι → ℂ) (lead : ℂ) {a b c d : ℝ}
    (hP : ∀ z ∈ boundary a b c d, (splitPolynomial s α lead).eval z ≠ 0) :
    ContinuousOn (fun z => phi s α lead 0 z) (boundary a b c d) := by
  let P := splitPolynomial s α lead
  have hp : ∀ z : ℂ, phi s α lead 0 z = -(P.derivative.eval z/P.eval z) := by
    intro z
    rw [phi, zero_div, AddZeroClass.add_zero, logDeriv_apply]
    change -(deriv (fun w => P.eval w) z/P.eval z) = _
    rw [Polynomial.deriv]
  simp only [hp]
  exact (P.derivative.continuous.continuousOn.div P.continuous.continuousOn hP).neg

/-- The signed contour receives the additional simple pole of unit
residue. Repeated polynomial roots are still counted by their indices. -/
theorem split_principal_weighted_residues {ι : Type*} (s : Finset ι) (α : ι → ℂ)
    (lead : ℂ) {a b c d : ℝ} (ha : a < 1) (hb : 1 < b) (hc : c < 0) (hd : 0 < d)
    {K : ℂ → ℂ} {U : Set ℂ} (hu : IsOpen U) (hbox : region a b c d ⊆ U)
    (hK : DifferentiableOn ℂ K U)
    (hP : ∀ z ∈ boundary a b c d, (splitPolynomial s α lead).eval z ≠ 0) :
    rectIntegral (fun z => phi s α lead 1 z*K z) a b c d =
      ((2 : ℂ)*Real.pi*I)*(K 1-∑ i ∈ crossed s α a b c d, K (α i)) := by
  classical
  have hab : a ≤ b := ha.le.trans hb.le
  have hcd : c ≤ d := hc.le.trans hd.le
  have h₁ : (1 : ℂ) ∈ region a b c d := by
    simp only [region,mem_reProdIm,mem_Icc,one_re,one_im]
    exact ⟨⟨ha.le,hb.le⟩,⟨hc.le,hd.le⟩⟩
  have hnot : (1 : ℂ) ∉ boundary a b c d := by
    intro h
    simp only [boundary,mem_union,mem_reProdIm,mem_insert_iff,mem_singleton_iff,one_re,one_im] at h
    rcases h with ⟨_,he|he⟩|⟨he|he,_⟩ <;> linarith
  have hbd : boundary a b c d ⊆ U := (boundary_subset hab hcd).trans hbox
  have hKc : ContinuousOn K (boundary a b c d) := hK.continuousOn.mono hbd
  have hpc : ContinuousOn (fun z : ℂ => (z-1)⁻¹) (boundary a b c d) := by
    apply (continuous_id.sub continuous_const).continuousOn.inv₀
    intro z hz
    have hne : z ≠ 1 := fun he => hnot (he ▸ hz)
    exact sub_ne_zero.mpr hne
  have hI : EdgesIntegrable (fun z => phi s α lead 0 z*K z) a b c d :=
    edgesIntegrable_of_continuousOn_boundary hab hcd ((continuous_phi_zero_on_boundary s α lead hP).mul hKc)
  have hIp : EdgesIntegrable (fun z : ℂ => K z*(z-1)⁻¹) a b c d :=
    edgesIntegrable_of_continuousOn_boundary hab hcd (hKc.mul hpc)
  have hsplit : EqOn (fun z => phi s α lead 1 z*K z)
      (fun z => phi s α lead 0 z*K z+K z*(z-1)⁻¹) (boundary a b c d) := by
    intro z _
    simp only [phi,zero_div,AddZeroClass.add_zero,one_div]
    ring
  have hpole := weighted_pole hab hcd hu hbox hK 1 hnot
  rw [if_pos h₁] at hpole
  rw [rectIntegral_congr hab hcd hsplit, rectIntegral_add hI hIp,
    split_weighted_residues s α lead hab hcd hu hbox hK hP, hpole]
  ring

/-- The principal correction contributes the exact linear smoothing
main term on the original one-sided rectangle. -/
theorem split_principal_smoothing_residues {ι : Type*} (s : Finset ι) (α : ι → ℂ)
    (lead : ℂ) {σ T y h : ℝ} (hσ : σ ∈ Icc (1/4 : ℝ) (3/8)) (hT : 0 < T)
    (hy : 0 < y) (hh : 0 < h)
    (hP : ∀ z ∈ boundary σ 2 (-T) T, (splitPolynomial s α lead).eval z ≠ 0) :
    let K := smoothingKernel y (y+h) h
    rectIntegral (fun z => phi s α lead 1 z*K z) σ 2 (-T) T =
      ((2 : ℂ)*Real.pi*I)*((y+h/2 : ℝ)-∑ i ∈ crossed s α σ 2 (-T) T, K (α i)) := by
  let K := smoothingKernel y (y+h) h
  have hbox : region σ 2 (-T) T ⊆ {z : ℂ | 0 < z.re} := by
    intro z hz
    have hs := (mem_reProdIm.1 hz).1.1
    change 0 < z.re
    linarith [hσ.1]
  have hform := split_principal_weighted_residues s α lead
    (show σ < 1 by linarith [hσ.2]) (by norm_num : (1 : ℝ) < 2)
    (neg_lt_zero.mpr hT) hT
    (isOpen_lt continuous_const continuous_re) hbox
    (smoothingKernel_right y (y+h) h hy (by linarith) hh) hP
  rw [smoothingKernel_at_one y h hh] at hform
  exact hform

/-- Removing the average adds the original cutoff error and half the
smoothing interval to the centered main term. -/
theorem principal_unsmoothing_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (y H : ℕ)
    (hH : 0 < H) :
    ‖(∑ n ∈ Finset.range (y+1), χ n*(ArithmeticFunction.vonMangoldt n : ℝ))-(y : ℂ)‖ ≤
      ‖(∫ v : ℝ in (y : ℝ)..((y+H : ℕ) : ℝ), finitePrimePowerStep χ (y+H) v)/(H : ℂ)-
        ((y : ℝ)+(H : ℝ)/2 : ℝ)‖ +
        (H : ℝ)*Real.log (y+H : ℕ)+(H : ℝ)/2 := by
  let S := ∑ n ∈ Finset.range (y+1), χ n*(ArithmeticFunction.vonMangoldt n : ℝ)
  let A := (∫ v : ℝ in (y : ℝ)..((y+H : ℕ) : ℝ), finitePrimePowerStep χ (y+H) v)/(H : ℂ)
  let M : ℂ := ((y : ℝ)+(H : ℝ)/2 : ℝ)
  have hEq : S-(y : ℂ) = (A-M)+(S-A)+(M-y) := by ring
  have hnorm : ‖M-y‖ = (H : ℝ)/2 := by
    have h : M-y = (((H : ℝ)/2 : ℝ) : ℂ) := by
      dsimp [M]
      push_cast
      ring
    rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hdiff : ‖S-A‖ ≤ (H : ℝ)*Real.log (y+H : ℕ) := by
    rw [norm_sub_rev]
    exact unsmoothing_bound χ y H hH
  change ‖S-(y : ℂ)‖ ≤ ‖A-M‖ + (H : ℝ)*Real.log (y+H : ℕ)+(H : ℝ)/2
  rw [hEq]
  linarith only [norm_add_le ((A-M)+(S-A)) (M-y), norm_add_le (A-M) (S-A), hnorm, hdiff]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedPrincipalPole
