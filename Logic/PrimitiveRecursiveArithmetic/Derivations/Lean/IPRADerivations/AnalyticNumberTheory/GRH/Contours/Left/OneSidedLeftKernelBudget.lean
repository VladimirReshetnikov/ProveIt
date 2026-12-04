import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedKernelBins
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorContourResidues

/-!
# The left contour integral over the report's signed bins

Enlarge the absolute integral to both complete collections of unit bins.
The exact bin majorant specializes to the original selected vertical
line, with endpoints shared by adjacent integrals.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedLeftKernelBudget

open Complex MeasureTheory Set
open QuarticTaylorContour (bins bottom weight)
open OneSidedKernelBins (norm_smoothingKernel_left_bin)
open OneSidedHorizontalError (smoothingKernel)
open QuarticTaylorContourResidues (smoothingKernel_right)
open OneSidedLocalMajorant (phi)
open OneSidedSplitPolynomial (splitPolynomial)
open scoped Interval BigOperators

theorem integral_signed_bins (J : ℕ) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in -((J : ℝ)+1)..((J : ℝ)+1), f t) =
      ∑ b ∈ bins J, ∫ t in bottom b..(bottom b+1), f t := by
  let N := J+1
  have hpos := intervalIntegral.sum_integral_adjacent_intervals
    (μ := volume) (a := fun j : ℕ => (j : ℝ)) (n := N)
    (fun j _ => hf.intervalIntegrable (j : ℝ) ((j+1 : ℕ) : ℝ))
  have hneg := intervalIntegral.sum_integral_adjacent_intervals
    (μ := volume) (a := fun j : ℕ => -(j : ℝ)) (n := N)
    (fun j _ => hf.intervalIntegrable (-(j : ℝ)) (-((j+1 : ℕ) : ℝ)))
  have hneg' : (∑ j ∈ Finset.range N, ∫ t in -((j : ℝ)+1)..-(j : ℝ), f t) =
      ∫ t in -(N : ℝ)..0, f t := by
    have h : (∑ j ∈ Finset.range N, ∫ t in -(j : ℝ)..-((j : ℝ)+1), f t) =
        ∫ t in (0 : ℝ)..-(N : ℝ), f t := by
      simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,neg_zero] using hneg
    calc
      _ = ∑ j ∈ Finset.range N, -(∫ t in -(j : ℝ)..-((j : ℝ)+1), f t) := by
        exact Finset.sum_congr rfl (fun j _ => (intervalIntegral.integral_symm (f := f) (μ := volume) (-(j : ℝ)) (-((j : ℝ)+1))))
      _ = _ := by rw [Finset.sum_neg_distrib,h,intervalIntegral.integral_symm,neg_neg]
  have hjoin := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (-(N : ℝ)) 0) (hf.intervalIntegrable 0 (N : ℝ))
  have hpos' : (∑ j ∈ Finset.range N, ∫ t in (j : ℝ)..((j : ℝ)+1), f t) =
      ∫ t in (0 : ℝ)..(N : ℝ), f t := by
    simpa only [Nat.cast_add,Nat.cast_zero,Nat.cast_one] using hpos
  have hsum : (∑ b ∈ bins J, ∫ t in bottom b..(bottom b+1), f t) =
      (∑ j ∈ Finset.range N, ∫ t in -((j : ℝ)+1)..-(j : ℝ), f t)+
        (∑ j ∈ Finset.range N, ∫ t in (j : ℝ)..((j : ℝ)+1), f t) := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_product (Finset.range N) (Finset.univ : Finset Bool)
      (fun b => ∫ t in bottom b..(bottom b+1), f t)).trans ?_
    simp only [Fintype.sum_bool]
    apply Finset.sum_congr rfl
    intro j _
    simp only [bottom,Bool.false_eq_true,if_false,if_true]
    rw [show -(j : ℝ)-1 = -((j : ℝ)+1) by ring,
      show -((j : ℝ)+1)+1 = -(j : ℝ) by ring, _root_.add_comm]
  rw [hsum,hneg',hpos',hjoin]
  simp only [N,Nat.cast_add,Nat.cast_one]

/-- The weighted unit-bin budget controls any shortened vertical line at
the same selected abscissa. -/
theorem weighted_left_integral_le (f : ℝ → ℂ) (hf : Continuous f)
    (H J : ℕ) {y h c T : ℝ}
    (hy : 100 ≤ y) (hh : 0 < h) (hsmall : h ≤ (11/10)*Real.sqrt y)
    (hH : y ≤ h*(H : ℝ)) (hc : c ∈ Icc (1/4 : ℝ) (3/8))
    (hT₀ : 0 ≤ T) (hT : T ≤ (J : ℝ)+1) :
    ‖∫ t in -T..T, f t*smoothingKernel y (y+h) h ⟨c,t⟩‖ ≤
      y^(3/8 : ℝ)*(∑ b ∈ bins J, weight H b.1*(∫ t in bottom b..(bottom b+1), ‖f t‖)) := by
  let K := smoothingKernel y (y+h) h
  let w := fun t : ℝ => (⟨c,t⟩ : ℂ)
  let F := fun t : ℝ => ‖f t*K (w t)‖
  have hw : Continuous w :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hKc : Continuous (K ∘ w) := by
    rw [← continuousOn_univ]
    refine (smoothingKernel_right y (y+h) h (by linarith) (by linarith) hh).continuousOn.comp
      hw.continuousOn (fun t _ => ?_)
    change 0 < c
    linarith [hc.1]
  have hFc : Continuous F := (hf.mul hKc).norm
  have hmono : (∫ t in -T..T, F t) ≤ ∫ t in -((J : ℝ)+1)..((J : ℝ)+1), F t :=
    intervalIntegral.integral_mono_interval (neg_le_neg hT) (neg_le_self hT₀) hT
      (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) (hFc.intervalIntegrable _ _)
  refine (intervalIntegral.norm_integral_le_integral_norm (neg_le_self hT₀)).trans (hmono.trans ?_)
  rw [integral_signed_bins J F hFc]
  have hbin (b : ℕ × Bool) : (∫ t in bottom b..(bottom b+1), F t) ≤
      y^(3/8 : ℝ)*weight H b.1*(∫ t in bottom b..(bottom b+1), ‖f t‖) := by
    let B := y^(3/8 : ℝ)*weight H b.1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith) (hFc.intervalIntegrable _ _)
      ((continuous_const.mul hf.norm).intervalIntegrable _ _)
    intro t ht
    change ‖f t*K (w t)‖ ≤ B*‖f t‖
    rw [norm_mul, _root_.mul_comm B]
    exact mul_le_mul_of_nonneg_left (norm_smoothingKernel_left_bin H b hy hh hsmall hH hc ht) (norm_nonneg _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  exact (hbin b).trans_eq (by ring)

/-- Nonvanishing on the selected left line gives a continuous
logarithmic derivative along the line. -/
theorem continuous_phi_left {ι : Type*} (s : Finset ι) (α : ι → ℂ) (lead : ℂ) (c : ℝ)
    (hP : ∀ t : ℝ, (splitPolynomial s α lead).eval ⟨c,t⟩ ≠ 0) :
    Continuous fun t : ℝ => phi s α lead 0 ⟨c,t⟩ := by
  let w := fun t : ℝ => (⟨c,t⟩ : ℂ)
  let P := splitPolynomial s α lead
  have hw : Continuous w :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have h : ∀ t : ℝ, phi s α lead 0 (w t) = -(P.derivative.eval (w t)/P.eval (w t)) := by
    intro t
    rw [phi,zero_div,AddZeroClass.add_zero,logDeriv_apply]
    change -(deriv (fun z => P.eval z) (w t)/P.eval (w t)) =
      -(P.derivative.eval (w t)/P.eval (w t))
    rw [Polynomial.deriv]
  change Continuous (fun t : ℝ => phi s α lead 0 (w t))
  simp_rw [h]
  exact ((P.derivative.continuous.comp hw).div (P.continuous.comp hw) hP).neg

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedLeftKernelBudget
