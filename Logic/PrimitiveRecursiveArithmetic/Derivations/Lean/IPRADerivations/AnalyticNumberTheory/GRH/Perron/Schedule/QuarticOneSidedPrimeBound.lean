import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorSmoothedBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorResidueBound
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedReportScale
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedWeightBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedUnsmoothing

/-!
# The one-sided prime-power estimate for the scheduled quartic factor

Read the actual compiled precision and original scale terms. From a
supplied certified right grid, the selected rational contour proves
the unsmoothed bound for the nonprincipal quartic character.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticOneSidedPrimeBound

open_ipra
open Complex MeasureTheory Set
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)
open QuarticTaylorDiskProgram (reportRoots leading)
open QuarticTaylorReturnedFactors (reportPolynomial)
open QuarticTaylorRightScan (precision)
open QuarticTaylorRightContour (read_precision)
open QuarticTaylorContour (bins bottom weight)
open QuarticTaylorSmoothedBound (report_smoothed_average_bound)
open QuarticTaylorResidueBound (crossed_sum_norm_le)
open QuarticCharacterReading (character)
open ComplexQuarticBoxCover (GridCertified)
open OneSidedLeftMesh (abscissa meshDivisions)
open OneSidedHorizontalMesh (height horizontalDivisions)
open OneSidedLocalMajorant (phi)
open OneSidedRectangleResidues (crossed)
open OneSidedHorizontalError (smoothingKernel)
open OneSidedRightEdgeError (rightErrorStage)
open OneSidedLeftKernelBudget (continuous_phi_left weighted_left_integral_le)
open OneSidedWeightBudget (weighted_signed_bins_le)
open OneSidedReportScale (reportL reportH reportJ report_scale_guards assemble_numerical_budget)
open OneSidedUnsmoothing (unsmoothing_6500)
open scoped Interval BigOperators

variable {n : ℕ}

/-- The original 6500 square-root bound for the literal quartic witness
at either cutoff, conditional on the finite certified grid. -/
theorem report_primePower_bound
    (m J L rightHeight D Y : PTm n) (e : Fin n → ℕ) (n₀ y : ℕ)
    (hn : 100 ≤ n₀) (hy : y = n₀ ∨ y = 2*n₀)
    (hm : Nat.Prime (4*termValue m e+1)) (hq : 4*termValue m e+1 ≤ n₀)
    (hJ : termValue J e = reportJ (4*termValue m e+1) y)
    (hL : termValue L e = reportL n₀) (hR : termValue rightHeight e = termValue J e+8)
    (hD : 0 < termValue D e) (hY : termValue Y e = y+reportH y)
    {stages radii}
    (hc : GridCertified (termValue m e) (termValue L e) (termValue rightHeight e)
      (termValue D e) stages radii) :
    ‖∑ r ∈ Finset.range (y+1), (character (termValue m e) hm) r *
      (ArithmeticFunction.vonMangoldt r : ℝ)‖ ≤ 6500*Real.sqrt y*(termValue L e : ℝ)^2 := by
  let H := reportH y
  let q := 4*termValue m e+1
  let s := rightErrorStage J Y
  let k := precision m J D s
  let R := reportRoots m J k
  let ids := Finset.range (termValue (length R) e)
  let α := fun i => readGaussian (entry R (num i)) e
  let lead := readGaussian (leading m J k) e
  let K := smoothingKernel y (termValue Y e) H
  let jMax := termValue J e
  let d := fun j : ℕ => Real.log (1600*(q : ℝ)*(j+8)^2)
  let B := ∑ v ∈ bins jMax, weight H v.1*d v.1
  let M := horizontalDivisions ids.card
  let N := meshDivisions ids.card jMax (termValue Y e)
  obtain ⟨hy100,hH10,hL8,hHsquared,hsmall,hdyadic,hd,hlogH,hlogY⟩ :=
    report_scale_guards n₀ q y hn hm.pos hq hy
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
  have hheight : 10^6*((q : ℝ)+20)^2*((termValue Y e : ℝ)+1)^3 ≤ (jMax : ℝ) := by
    have hn : 10^6*(q+20)^2*(termValue Y e+1)^3 ≤ jMax := by
      dsimp only [jMax]
      rw [hY,hJ,reportJ]
      dsimp only [q]
      omega
    exact_mod_cast hn
  obtain ⟨a,ha,b,hb,hc',hT,hcut,hleft,hclear,hleft_cost,haverage⟩ :=
    report_smoothed_average_bound m J L rightHeight D Y e y H (by omega) hH₁ hY
      hm hL₀ hD hJ₁ hRT hR.le hheight hc
  let c := abscissa N a
  let T := height jMax M b
  have hT₀ : 0 ≤ T := (Nat.cast_nonneg jMax).trans hT.1
  have hk : 3 ≤ termValue k e := by
    change 3 ≤ termValue (precision m J D s) e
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
      have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hm.pos
      have hj₁ : (8 : ℝ) ≤ (v.1 : ℝ)+8 := by linarith [Nat.cast_nonneg (α := ℝ) v.1]
      have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hj₁ 2
      have hh := mul_le_mul hq₁ hs (by norm_num : (0 : ℝ) ≤ 8^2) (by positivity : (0 : ℝ) ≤ q)
      nlinarith only [hh]
  have hBmax : B ≤ 2*(41/4)*(termValue L e : ℝ)^2 := by
    have hsum := weighted_signed_bins_le H jMax q (termValue L e : ℝ) hm.pos hH10 hL8' hd hlogH
    change B ≤ _ at hsum
    nlinarith only [hsum]
  have hres :
      (∑ i ∈ crossed ids α c 2 (-T) T, ‖K (α i)‖) ≤
        ((9/8)*Real.sqrt y)*14*B := by
    have hh := crossed_sum_norm_le m J k e H (termValue L e)
      hm hk hyR hH₀ hsmall hHR hL₀ hdyadic hc' hT.2 hclear hcut
    simpa only [K,B,d,q,hY'] using hh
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
  exact unsmoothing_6500 (character (termValue m e) hm) y H (termValue L e)
    hy100 (by omega) hL8 hsmall hlogY hAvg

private theorem transport_grid {m m' L L' H H' D D' : ℕ}
    (hm : m' = m) (hL : L' = L) (hH : H' = H) (hD : D' = D)
    (h : ∃ a b, GridCertified m L H D a b) :
    ∃ a b, GridCertified m' L' H' D' a b := by
  subst m'
  subst L'
  subst H'
  subst D'
  exact h

private theorem transport_primePower_bound {m m' L L' y : ℕ} (hm : m' = m) (hL : L' = L)
    {hp : Nat.Prime (4*m+1)} {hp' : Nat.Prime (4*m'+1)}
    (h : ‖∑ r ∈ Finset.range (y+1), (character m' hp') r *
      (ArithmeticFunction.vonMangoldt r : ℝ)‖ ≤ 6500*Real.sqrt y*(L' : ℝ)^2) :
    ‖∑ r ∈ Finset.range (y+1), (character m hp) r *
      (ArithmeticFunction.vonMangoldt r : ℝ)‖ ≤ 6500*Real.sqrt y*(L : ℝ)^2 := by
  subst m'
  subst L'
  exact h

/-- Standard-model endpoint at either cutoff. The input grid is at
the exact report height, and the polynomial is the scheduled split
applied to numeral codes for those parameters. -/
theorem quartic_primePower_bound
    (m n₀ y D : ℕ) (hn : 100 ≤ n₀) (hy : y = n₀ ∨ y = 2*n₀)
    (hm : Nat.Prime (4*m+1)) (hq : 4*m+1 ≤ n₀) (hD : 0 < D)
    {stages radii}
    (hc : GridCertified m (reportL n₀) (reportJ (4*m+1) y+8) D stages radii) :
    ‖∑ r ∈ Finset.range (y+1), (character m hm) r*(ArithmeticFunction.vonMangoldt r : ℝ)‖ ≤
      6500*Real.sqrt y*(reportL n₀ : ℝ)^2 := by
  let e : Fin 0 → ℕ := Fin.elim0
  let mT : PTm 0 := num m
  let JT : PTm 0 := num (reportJ (4*m+1) y)
  let LT : PTm 0 := num (reportL n₀)
  let RT : PTm 0 := num (reportJ (4*m+1) y+8)
  let DT : PTm 0 := num D
  let YT : PTm 0 := num (y+reportH y)
  have hm' : Nat.Prime (4*termValue mT e+1) := by simpa only [mT,eval_numeral] using hm
  have hq' : 4*termValue mT e+1 ≤ n₀ := by simpa only [mT,eval_numeral] using hq
  have hJ' : termValue JT e = reportJ (4*termValue mT e+1) y := by
    simp only [JT,mT,eval_numeral]
  have hL' : termValue LT e = reportL n₀ := eval_numeral _ _
  have hR' : termValue RT e = termValue JT e+8 := by simp only [RT,JT,eval_numeral]
  have hD' : 0 < termValue DT e := by simpa only [DT,eval_numeral] using hD
  have hY' : termValue YT e = y+reportH y := eval_numeral _ _
  have hmR : termValue mT e = m := eval_numeral _ _
  have hRR : termValue RT e = reportJ (4*m+1) y+8 := eval_numeral _ _
  have hDR : termValue DT e = D := eval_numeral _ _
  have hGrid : ∃ a b, GridCertified (termValue mT e) (termValue LT e)
      (termValue RT e) (termValue DT e) a b :=
    transport_grid hmR hL' hRR hDR ⟨stages,radii,hc⟩
  obtain ⟨a,b,hab⟩ := hGrid
  have ht := report_primePower_bound mT JT LT RT DT YT e n₀ y hn hy hm' hq' hJ' hL' hR' hD' hY' hab
  exact transport_primePower_bound hmR hL' ht

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticOneSidedPrimeBound
