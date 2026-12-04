import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.QuadraticTaylorSmoothedBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorResidueBound
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedReportScale
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedWeightBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedUnsmoothing

/-!
# The report's one-sided estimate for the literal quadratic character

The original smoothing, signed-bin weights, and unsmoothing bounds
give 6500 times the square-root scale for the actual quadratic split,
conditionally on its finite checked right-box certificate.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticOneSidedPrimeBound

open_ipra
open Set
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)
open QuadraticCharacterReading (character character_ne_principal)
open QuadraticTaylorSplit (reportRoots leading reportPolynomial)
open QuadraticTaylorRightContour (precision read_precision)
open QuadraticTaylorSmoothedBound (report_smoothed_average_bound)
open QuadraticRightBoxGrid (GridCertified)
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

private theorem reported_bin_count (q J k : PTm n) (e : Fin n → ℕ)
    (hq : Nat.Prime (termValue q e)) (hq₂ : termValue q e ≠ 2) (hk : 3 ≤ termValue k e)
    (j : ℕ) (hj : j ≤ termValue J e) (a : ℝ)
    (hheight : |a+1/2| ≤ (j : ℝ)+1/2) (picked : Finset ℕ)
    (hsub : picked ⊆ Finset.range (termValue (length (reportRoots q J k)) e))
    (hbin : ∀ i ∈ picked,
      let z := readGaussian (entry (reportRoots q J k) (num i)) e
      1/4 ≤ z.re ∧ z.re ≤ 2 ∧ a ≤ z.im ∧ z.im ≤ a+1) :
    (picked.card : ℝ) ≤ 14*Real.log (1600*(termValue q e : ℝ)*(j+8)^2) := by
  letI : NeZero (termValue q e) := ⟨hq.ne_zero⟩
  let c : ℂ := ⟨2,a+1/2⟩
  have hdisk := NonprincipalApproximantDiskBounds.approximant_disk_inputs
    (character (termValue q e) hq) (character_ne_principal _ hq hq₂) j
    (reportPolynomial q J k e) c rfl hheight
  obtain ⟨hu,hl⟩ := hdisk (fun z hz => by
    have hJ : (j : ℝ) ≤ termValue J e := by exact_mod_cast hj
    have hmem := QuarticTaylorApproximation.left_disk_mem_inner_disk (termValue J e) rfl
      (hheight.trans (add_le_add hJ le_rfl)) hz
    have h := QuadraticTaylorDiskError.reportPolynomial_error q J k e hq hq₂ (by omega) hmem
    exact h.trans ((pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num) hk).trans_eq (by norm_num)))
  exact bin_count_of_disk_inputs _ _ _ (termValue q e) j a picked hsub hbin hu hl

/-- The original 6500 square-root bound for the literal quadratic witness
at either cutoff, conditional on the finite certified grid. -/
theorem report_primePower_bound
    (q J L rightHeight D Y : PTm n) (e : Fin n → ℕ) (n₀ y : ℕ)
    (hn : 100 ≤ n₀) (hy : y = n₀ ∨ y = 2*n₀)
    (hq : Nat.Prime (termValue q e)) (hq₂ : termValue q e ≠ 2) (hq₀ : termValue q e ≤ n₀)
    (hJ : termValue J e = reportJ (termValue q e) y)
    (hL : termValue L e = reportL n₀) (hR : termValue rightHeight e = termValue J e+8)
    (hD : 0 < termValue D e) (hY : termValue Y e = y+reportH y)
    (hc : GridCertified (termValue q e) (termValue J e) (termValue L e) (termValue rightHeight e)
      (termValue D e)) :
    ‖∑ r ∈ Finset.range (y+1), (character (termValue q e) hq) r *
      (ArithmeticFunction.vonMangoldt r : ℝ)‖ ≤ 6500*Real.sqrt y*(termValue L e : ℝ)^2 := by
  let H := reportH y
  let modulus := termValue q e
  let s := rightErrorStage J Y
  let k := precision q J D s
  let R := reportRoots q J k
  let ids := Finset.range (termValue (length R) e)
  let α := fun i => readGaussian (entry R (num i)) e
  let lead := readGaussian (leading q J k) e
  let K := smoothingKernel y (termValue Y e) H
  let jMax := termValue J e
  let d := fun j : ℕ => Real.log (1600*(modulus : ℝ)*(j+8)^2)
  let B := ∑ v ∈ bins jMax, weight H v.1*d v.1
  let M := horizontalDivisions ids.card
  let N := meshDivisions ids.card jMax (termValue Y e)
  obtain ⟨hy100,hH10,hL8,hHsquared,hsmall,hdyadic,hd,hlogH,hlogY⟩ :=
    report_scale_guards n₀ modulus y hn hq.pos hq₀ hy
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
    report_smoothed_average_bound q J L rightHeight D Y e y H (by omega) hH₁ hY
      hq hq₂ hL₀ hD hJ₁ hRT hR.le hheight hc
  let c := abscissa N a
  let T := height jMax M b
  have hT₀ : 0 ≤ T := (Nat.cast_nonneg jMax).trans hT.1
  have hk : 3 ≤ termValue k e := by
    change 3 ≤ termValue (precision q J D s) e
    rw [read_precision, QuarticSplitLogDerivative.comparisonPrecision]
    omega
  have hB₀ : 0 ≤ B := by
    apply Finset.sum_nonneg
    intro v _
    apply mul_nonneg
    · unfold weight
      split
      · norm_num
      · split <;> positivity
    · apply Real.log_nonneg
      have hq₁ : (1 : ℝ) ≤ modulus := by exact_mod_cast hq.pos
      have hj₁ : (8 : ℝ) ≤ (v.1 : ℝ)+8 := by linarith [Nat.cast_nonneg (α := ℝ) v.1]
      have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hj₁ 2
      have hh := mul_le_mul hq₁ hs (by norm_num : (0 : ℝ) ≤ 8^2) (by positivity : (0 : ℝ) ≤ modulus)
      nlinarith only [hh]
  have hBmax : B ≤ 2*(41/4)*(termValue L e : ℝ)^2 := by
    have hsum := weighted_signed_bins_le H jMax modulus (termValue L e : ℝ) hq.pos hH10 hL8' hd hlogH
    change B ≤ _ at hsum
    nlinarith only [hsum]
  have hres :
      (∑ i ∈ crossed ids α c 2 (-T) T, ‖K (α i)‖) ≤
        ((9/8)*Real.sqrt y)*14*B := by
    have hh := crossed_sum_norm_le_of_bin_count ids α modulus jMax H (termValue L e)
      (reported_bin_count q J k e hq hq₂ hk) hyR hH₀ hsmall hHR hL₀ hdyadic hc' hT.2 hclear hcut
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
  exact unsmoothing_6500 (character (termValue q e) hq) y H (termValue L e)
    hy100 (by omega) hL8 hsmall hlogY hAvg

private theorem transport_primePower_bound {q q' L L' y : ℕ} (hq : q' = q) (hL : L' = L)
    {hp : Nat.Prime q} {hp' : Nat.Prime q'}
    (h : ‖∑ r ∈ Finset.range (y+1), (character q' hp') r *
      (ArithmeticFunction.vonMangoldt r : ℝ)‖ ≤ 6500*Real.sqrt y*(L' : ℝ)^2) :
    ‖∑ r ∈ Finset.range (y+1), (character q hp) r *
      (ArithmeticFunction.vonMangoldt r : ℝ)‖ ≤ 6500*Real.sqrt y*(L : ℝ)^2 := by
  subst q'
  subst L'
  exact h

/-- The standard-model bound at either literal cutoff with a supplied
finite quadratic grid certificate. -/
theorem quadratic_primePower_bound
    (q n₀ y D : ℕ) (hn : 100 ≤ n₀) (hy : y = n₀ ∨ y = 2*n₀)
    (hq : Nat.Prime q) (hq₂ : q ≠ 2) (hq₀ : q ≤ n₀) (hD : 0 < D)
    (hc : GridCertified q (reportJ q y) (reportL n₀) (reportJ q y+8) D) :
    ‖∑ r ∈ Finset.range (y+1), (character q hq) r*(ArithmeticFunction.vonMangoldt r : ℝ)‖ ≤
      6500*Real.sqrt y*(reportL n₀ : ℝ)^2 := by
  let e : Fin 0 → ℕ := Fin.elim0
  let qT : PTm 0 := num q
  let JT : PTm 0 := num (reportJ q y)
  let LT : PTm 0 := num (reportL n₀)
  let RT : PTm 0 := num (reportJ q y+8)
  let DT : PTm 0 := num D
  let YT : PTm 0 := num (y+reportH y)
  have hqR : termValue qT e = q := eval_numeral _ _
  have hLR : termValue LT e = reportL n₀ := eval_numeral _ _
  have hq' : Nat.Prime (termValue qT e) := by simpa only [hqR] using hq
  have hq₂' : termValue qT e ≠ 2 := by simpa only [hqR] using hq₂
  have hq₀' : termValue qT e ≤ n₀ := by simpa only [hqR] using hq₀
  have hJ' : termValue JT e = reportJ (termValue qT e) y := by
    simp only [JT,hqR,eval_numeral]
  have hR' : termValue RT e = termValue JT e+8 := by simp only [RT,JT,eval_numeral]
  have hD' : 0 < termValue DT e := by simpa only [DT,eval_numeral] using hD
  have hY' : termValue YT e = y+reportH y := eval_numeral _ _
  have hc' : GridCertified (termValue qT e) (termValue JT e) (termValue LT e)
      (termValue RT e) (termValue DT e) := by
    simpa only [qT,JT,LT,RT,DT,eval_numeral] using hc
  have h := report_primePower_bound qT JT LT RT DT YT e n₀ y hn hy hq' hq₂' hq₀'
    hJ' hLR hR' hD' hY' hc'
  exact transport_primePower_bound hqR hLR h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticOneSidedPrimeBound
