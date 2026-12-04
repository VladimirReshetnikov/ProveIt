import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.NonprincipalSelectedAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorResidueBound
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedReportScale
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedWeightBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedUnsmoothing

/-!
# The report's one-sided estimate for an arbitrary nonprincipal character

The original smoothing, signed-bin weights, and unsmoothing bounds
give 6500 times the square-root scale for the presented split at the actual modulus,
conditionally on its finite checked right-box certificate.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOneSidedPrimeBound

open_ipra
open Set
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open DirichletCharacter
open NonprincipalExponentCoefficient (TableMatches)
open NonprincipalExponentRightBox (GridCertified)
open QuadraticTaylorRightContour (precision read_precision)
open NonprincipalSelectedAverage (selected_average)
open OneSidedSplitPolynomial (splitPolynomial)
open QuarticTaylorApproximation (anchor innerRadius)
open QuarticTaylorContour (bins weight bottom)
open QuarticTaylorResidueBins (bin_count_of_disk_inputs)
open QuarticTaylorResidueBound (crossed_sum_norm_le_of_bin_count)
open OneSidedLeftMesh (meshDivisions abscissa)
open OneSidedHorizontalMesh (horizontalDivisions height)
open OneSidedHorizontalError (smoothingKernel)
open OneSidedLocalMajorant (phi)
open OneSidedRectangleResidues (crossed)
open OneSidedLeftKernelBudget (continuous_phi_left weighted_left_integral_le)
open OneSidedRightEdgeError (rightErrorStage)
open OneSidedWeightBudget (weighted_signed_bins_le)
open OneSidedReportScale (reportL reportH reportJ report_scale_guards assemble_numerical_budget)
open OneSidedUnsmoothing (unsmoothing_6500)
open scoped Interval BigOperators

variable {n : ℕ}

private theorem reported_bin_count (ids : Finset ℕ) (α : ℕ → ℂ) (lead : ℂ)
    (q J : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hApprox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
      ‖(splitPolynomial ids α lead).eval z-χ.LFunction z‖ ≤ 1/8)
    (j : ℕ) (hj : j ≤ J) (a : ℝ) (hheight : |a+1/2| ≤ (j : ℝ)+1/2)
    (picked : Finset ℕ) (hsub : picked ⊆ ids)
    (hbin : ∀ i ∈ picked, 1/4 ≤ (α i).re ∧ (α i).re ≤ 2 ∧ a ≤ (α i).im ∧ (α i).im ≤ a+1) :
    (picked.card : ℝ) ≤ 14*Real.log (1600*(q : ℝ)*(j+8)^2) := by
  let c : ℂ := ⟨2,a+1/2⟩
  have hdisk := NonprincipalApproximantDiskBounds.approximant_disk_inputs χ hχ j
    (splitPolynomial ids α lead) c rfl hheight
  obtain ⟨hu,hl⟩ := hdisk (fun z hz => by
    have hJ : (j : ℝ) ≤ J := by exact_mod_cast hj
    exact hApprox z (QuarticTaylorApproximation.left_disk_mem_inner_disk J rfl
      (hheight.trans (_root_.add_le_add hJ le_rfl)) hz))
  exact bin_count_of_disk_inputs _ _ _ q j a picked hsub hbin hu hl

/-- The original 6500 square-root bound for a presented split of an arbitrary nonprincipal character
at either cutoff, conditional on the finite certified grid. -/
theorem report_primePower_bound
    (ids : Finset ℕ) (α : ℕ → ℂ) (lead : ℂ)
    (C q h J L rightHeight D Y : PTm n) (e : Fin n → ℕ) (n₀ y : ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : TableMatches C q h e χ)
    (hn : 100 ≤ n₀) (hy : y = n₀ ∨ y = 2*n₀)
    (hq₀ : termValue q e ≤ n₀)
    (hJ : termValue J e = reportJ (termValue q e) y)
    (hL : termValue L e = reportL n₀) (hR : termValue rightHeight e = termValue J e+8)
    (hD : 0 < termValue D e) (hY : termValue Y e = y+reportH y)
    (hc : GridCertified C q h J L rightHeight D e)
    (hApprox : ∀ z, ‖z-(anchor (termValue J e) : ℂ)‖ ≤ innerRadius (termValue J e) →
      ‖(splitPolynomial ids α lead).eval z-χ.LFunction z‖ ≤
        (1/2 : ℝ)^(termValue (precision q J D (rightErrorStage J Y)) e)) :
    ‖∑ r ∈ Finset.range (y+1), χ r *
      (ArithmeticFunction.vonMangoldt r : ℝ)‖ ≤ 6500*Real.sqrt y*(termValue L e : ℝ)^2 := by
  let H := reportH y
  let modulus := termValue q e
  have hq : 0 < modulus := Nat.pos_of_ne_zero (NeZero.ne modulus)
  let s := rightErrorStage J Y
  let k := precision q J D s
  let K := smoothingKernel y (termValue Y e) H
  let jMax := termValue J e
  let d := fun j : ℕ => Real.log (1600*(modulus : ℝ)*(j+8)^2)
  let B := ∑ v ∈ bins jMax, weight H v.1*d v.1
  let M := horizontalDivisions ids.card
  let N := meshDivisions ids.card jMax (termValue Y e)
  obtain ⟨hy100,hH10,hL8,hHsquared,hsmall,hdyadic,hd,hlogH,hlogY⟩ :=
    report_scale_guards n₀ modulus y hn hq hq₀ hy
  rw [← hL] at hL8 hdyadic hd hlogH hlogY
  have hL₀ : 0 < termValue L e := by omega
  have hJ₁ : 1 ≤ termValue J e := by rw [hJ]; unfold reportJ; omega
  have hRT : termValue J e+1 ≤ termValue rightHeight e := by rw [hR]; omega
  have hH₁ : 1 ≤ H := by omega
  have hH₀ : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hyR : (100 : ℝ) ≤ y := by exact_mod_cast hy100
  have hHR : (y : ℝ) ≤ (H : ℝ)*H := by
    rw [← pow_two]
    exact_mod_cast hHsquared
  have hL8' : (8 : ℝ) ≤ termValue L e := by exact_mod_cast hL8
  have hY' : (termValue Y e : ℝ) = (y : ℝ)+H := by exact_mod_cast hY
  have hheight : 10^6*((modulus : ℝ)+20)^2*((termValue Y e : ℝ)+1)^3 ≤ (jMax : ℝ) := by
    have hn : 10^6*(modulus+20)^2*(termValue Y e+1)^3 ≤ jMax := by
      dsimp only [jMax]
      rw [hY,hJ,reportJ]
      dsimp only [modulus]
      omega
    exact_mod_cast hn
  obtain ⟨a,ha,b,hb,hc',hT,hcut,hleft,hclear,hleft_cost,haverage⟩ :=
    selected_average ids α lead C q h J L rightHeight D Y e y H χ hχ hh hrows
      (by omega) hH₁ hY hL₀ hD hJ₁ hRT hR.le hheight hc hApprox
  let c := abscissa N a
  let T := height jMax M b
  have hT₀ : 0 ≤ T := (Nat.cast_nonneg jMax).trans hT.1
  have hk : 3 ≤ termValue k e := by
    change 3 ≤ termValue (precision q J D s) e
    rw [read_precision, QuarticSplitLogDerivative.comparisonPrecision]
    omega
  have hsmallDisk : (1/2 : ℝ)^(termValue k e) ≤ 1/8 :=
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hk).trans_eq (by norm_num)
  have hB₀ : 0 ≤ B := by
    apply Finset.sum_nonneg
    intro v _
    apply mul_nonneg
    · unfold weight
      split
      · norm_num
      · split <;> positivity
    · apply Real.log_nonneg
      have hq₁ : (1 : ℝ) ≤ modulus := by exact_mod_cast hq
      have hj₁ : (8 : ℝ) ≤ (v.1 : ℝ)+8 := by linarith [Nat.cast_nonneg (α := ℝ) v.1]
      have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hj₁ 2
      have hh := mul_le_mul hq₁ hs (by norm_num : (0 : ℝ) ≤ 8^2) (by positivity : (0 : ℝ) ≤ modulus)
      nlinarith only [hh]
  have hBmax : B ≤ 2*(41/4)*(termValue L e : ℝ)^2 := by
    have hsum := weighted_signed_bins_le H jMax modulus (termValue L e : ℝ) hq hH10 hL8' hd hlogH
    change B ≤ _ at hsum
    nlinarith only [hsum]
  have hres :
      (∑ i ∈ crossed ids α c 2 (-T) T, ‖K (α i)‖) ≤
        ((9/8)*Real.sqrt y)*14*B := by
    have hh := crossed_sum_norm_le_of_bin_count ids α modulus jMax H (termValue L e)
      (reported_bin_count ids α lead (termValue q e) jMax χ hχ
        (fun z hz => (hApprox z hz).trans hsmallDisk)) hyR hH₀ hsmall hHR hL₀ hdyadic hc' hT.2 hclear hcut
    simpa only [K,B,d,modulus,hY'] using hh
  let f := fun t : ℝ => phi ids α lead 0 ⟨c,t⟩
  have hf : Continuous f := continuous_phi_left ids α lead c hleft
  have hleft0 :
      ‖∫ t in -T..T, f t*K ⟨c,t⟩‖ ≤ (y : ℝ)^(3/8 : ℝ)*
        (∑ v ∈ bins jMax, weight H v.1*(∫ t in bottom v..(bottom v+1), ‖f t‖)) := by
    simpa only [K,hY'] using
      weighted_left_integral_le f hf H jMax hyR hH₀ hsmall hHR hc' hT₀ hT.2
  have hleft_final :
      ‖∫ t in -T..T, f t*K ⟨c,t⟩‖ ≤ (y : ℝ)^(3/8 : ℝ)*(2800*B) :=
    hleft0.trans (mul_le_mul_of_nonneg_left hleft_cost (by positivity))
  have hnumeric :=
    assemble_numerical_budget hyR hB₀ hBmax hleft_final hres
  have hAvg := haverage.trans hnumeric
  rw [hY] at hAvg
  exact unsmoothing_6500 χ y H (termValue L e)
    hy100 (by omega) hL8 hsmall hlogY hAvg

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOneSidedPrimeBound
