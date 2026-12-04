import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.PrincipalSelectedAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightGridFormula
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorDiskError
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorResidueBound
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedReportScale
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedWeightBudget

/-!
# The centered one-sided estimate for the actual principal split

The finite principal right-box certificate and literal rational split
give the bound on the principal prime-power sum with the report's
linear main term subtracted.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalOneSidedPrimeBound

open_ipra
open Set DirichletCharacter
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)
open PrincipalTaylorSplit (reportRoots leading reportPolynomial)
open PrincipalTaylorDiskError (reportPolynomial_error report_disk_inputs)
open PrincipalRightPrecision (precision precision_ge_three)
open PrincipalSelectedAverage (selected_centered_average)
open PrincipalRightRationalGrid (GridCertified)
open OneSidedPrincipalAverageBudget (principal_unsmoothing_6500)
open OneSidedPrimeAverage (finitePrimePowerStep)
open ComplexQuarticBoxCover (left)
open QuarticTaylorContour (bins weight bottom)
open QuarticTaylorResidueBins (bin_count_of_disk_inputs)
open QuarticTaylorResidueBound (crossed_sum_norm_le_of_bin_count)
open OneSidedLeftMesh (meshDivisions abscissa safetyRadius)
open OneSidedHorizontalMesh (horizontalDivisions height)
open OneSidedHorizontalError (smoothingKernel)
open OneSidedLocalMajorant (phi)
open OneSidedSplitPolynomial (splitPolynomial)
open OneSidedRectangleResidues (crossed)
open OneSidedLeftKernelBudget (continuous_phi_left weighted_left_integral_le)
open OneSidedRightEdgeError (rightErrorStage)
open OneSidedWeightBudget (weighted_signed_bins_le)
open OneSidedReportScale (reportL reportH reportJ report_scale_guards assemble_numerical_budget)
open scoped Interval BigOperators

variable {n : ℕ}

/-- The report rectangle bounds the centered average for the actual
translated principal split. -/
theorem report_centered_average (q J L rightHeight D Y : PTm n) (e : Fin n → ℕ) (y H : ℕ)
    (hq : 0 < termValue q e)
    (hy : 1 ≤ y) (hH : 1 ≤ H) (hY : termValue Y e = y+H)
    (hL : 0 < termValue L e) (hD : 0 < termValue D e) (hJ : 1 ≤ termValue J e)
    (hlo : termValue J e+1 ≤ termValue rightHeight e)
    (hhi : termValue rightHeight e ≤ termValue J e+8)
    (hheight : 10^6*((termValue q e : ℝ)+20)^2*((termValue Y e : ℝ)+1)^3 ≤ (termValue J e : ℝ))
    (hc : GridCertified (termValue q e) (termValue J e) (termValue L e) (termValue rightHeight e) (termValue D e)) :
    let k := precision q J D (rightErrorStage J Y)
    let R := reportRoots q J k
    let s := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e
    let lead := readGaussian (leading q J k) e
    let jMax := termValue J e
    let N := meshDivisions s.card jMax (termValue Y e)
    let M := horizontalDivisions s.card
    let K := smoothingKernel y (termValue Y e) H
    let χ := (1 : DirichletCharacter ℂ (termValue q e))
    ∃ a ≤ N, ∃ b ≤ M,
      let c := abscissa N a
      let T := height jMax M b
      c ∈ Icc (1/4 : ℝ) (3/8) ∧ T ∈ Icc (jMax : ℝ) ((jMax : ℝ)+1) ∧
      (∀ i ∈ s, c ≤ (α i).re → (α i).re ≤ 2 → |(α i).im| ≤ T → (α i).re < left (termValue L e)) ∧
      (∀ t : ℝ, (splitPolynomial s α lead).eval ⟨c,t⟩ ≠ 0) ∧
      (∀ i ∈ s, safetyRadius s.card < |T-(α i).im| ∧ safetyRadius s.card < |-T-(α i).im|) ∧
      (∑ v ∈ bins jMax, weight H v.1*(∫ t in bottom v..(bottom v+1), ‖phi s α lead 1 ⟨c,t⟩‖)) ≤
        2800*(∑ v ∈ bins jMax, weight H v.1*Real.log (1600*(termValue q e : ℝ)*(v.1+8)^2)) ∧
      ‖(∫ v : ℝ in (y : ℝ)..(termValue Y e : ℝ), finitePrimePowerStep χ (termValue Y e) v)/(H : ℂ)-
        ((y : ℝ)+(H : ℝ)/2 : ℝ)‖ ≤
        (∑ i ∈ crossed s α c 2 (-T) T, ‖K (α i)‖)+
          (‖∫ t in -T..T, phi s α lead 1 ⟨c,t⟩*K ⟨c,t⟩‖+2)/(2*Real.pi) := by
  letI : NeZero (termValue q e) := ⟨hq.ne'⟩
  let k := precision q J D (rightErrorStage J Y)
  let R := reportRoots q J k
  let s := Finset.range (termValue (length R) e)
  let α := fun i => readGaussian (entry R (num i)) e
  let lead := readGaussian (leading q J k) e
  have hk : 3 ≤ termValue k e := precision_ge_three q J D (rightErrorStage J Y) e
  exact selected_centered_average s α lead q J L rightHeight D Y e y H hy hH hY hL hD hJ
    hlo hhi hheight hc (fun z hz => reportPolynomial_error q J k e hq (by omega) hz)

private theorem reported_bin_count (q J k : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hk : 3 ≤ termValue k e)
    (j : ℕ) (hj : j ≤ termValue J e) (a : ℝ)
    (hheight : |a+1/2| ≤ (j : ℝ)+1/2) (picked : Finset ℕ)
    (hsub : picked ⊆ Finset.range (termValue (length (reportRoots q J k)) e))
    (hbin : ∀ i ∈ picked,
      let z := readGaussian (entry (reportRoots q J k) (num i)) e
      1/4 ≤ z.re ∧ z.re ≤ 2 ∧ a ≤ z.im ∧ z.im ≤ a+1) :
    (picked.card : ℝ) ≤ 14*Real.log (1600*(termValue q e : ℝ)*(j+8)^2) := by
  let c : ℂ := ⟨2,a+1/2⟩
  obtain ⟨hu,hl⟩ := report_disk_inputs q J k e hq hk j hj c rfl hheight
  exact bin_count_of_disk_inputs _ _ _ (termValue q e) j a picked hsub hbin hu hl

private theorem continuous_principal_phi_left {ι : Type*} (s : Finset ι) (α : ι → ℂ)
    (lead : ℂ) (c : ℝ) (hc : c < 1)
    (hP : ∀ t : ℝ, (OneSidedSplitPolynomial.splitPolynomial s α lead).eval ⟨c,t⟩ ≠ 0) :
    Continuous fun t : ℝ => phi s α lead 1 ⟨c,t⟩ := by
  let w := fun t : ℝ => (⟨c,t⟩ : ℂ)
  have hw : Continuous w :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hrec : Continuous (fun t : ℝ => (1 : ℂ)/(w t-1)) := by
    refine continuous_const.div (hw.sub continuous_const) (fun t => sub_ne_zero.mpr ?_)
    intro he
    exact (ne_of_lt hc) (congrArg Complex.re he)
  have hphi (t : ℝ) : phi s α lead 1 (w t) = phi s α lead 0 (w t)+1/(w t-1) := by
    simp only [phi,zero_div,AddZeroClass.add_zero]
  change Continuous (fun t : ℝ => phi s α lead 1 (w t))
  simp_rw [hphi]
  exact (continuous_phi_left s α lead c hP).add hrec

/-- The original 6500 square-root bound for the literal principal witness
at either cutoff, conditional on the finite certified grid. -/
theorem report_primePower_bound
    (q J L rightHeight D Y : PTm n) (e : Fin n → ℕ) (n₀ y : ℕ)
    (hn : 100 ≤ n₀) (hy : y = n₀ ∨ y = 2*n₀)
    (hq : 0 < termValue q e) (hq₀ : termValue q e ≤ n₀)
    (hJ : termValue J e = reportJ (termValue q e) y)
    (hL : termValue L e = reportL n₀) (hR : termValue rightHeight e = termValue J e+8)
    (hD : 0 < termValue D e) (hY : termValue Y e = y+reportH y)
    (hc : GridCertified (termValue q e) (termValue J e) (termValue L e) (termValue rightHeight e)
      (termValue D e)) :
    ‖(∑ r ∈ Finset.range (y+1), (1 : DirichletCharacter ℂ (termValue q e)) r *
      (ArithmeticFunction.vonMangoldt r : ℝ))-(y : ℂ)‖ ≤ 6500*Real.sqrt y*(termValue L e : ℝ)^2 := by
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
    report_centered_average q J L rightHeight D Y e y H hq (by omega) hH₁ hY
      hL₀ hD hJ₁ hRT hR.le hheight hc
  let c := abscissa N a
  let T := height jMax M b
  have hT₀ : 0 ≤ T := (Nat.cast_nonneg jMax).trans hT.1
  have hk : 3 ≤ termValue k e := precision_ge_three q J D s e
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
      (reported_bin_count q J k e hq hk) hyR hH₀ hsmall hHR hL₀ hdyadic hc' hT.2 hclear hcut
    simpa only [K,B,d,modulus,hY'] using hh
  let f := fun t : ℝ => phi ids α lead 1 ⟨c,t⟩
  have hf : Continuous f := continuous_principal_phi_left ids α lead c (by linarith [hc'.2]) hleft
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
  exact principal_unsmoothing_6500 (1 : DirichletCharacter ℂ (termValue q e)) y H (termValue L e)
    hy100 (by omega) hL8 hsmall hlogY hAvg

private theorem transport_primePower_bound {q q' L L' y : ℕ} (hq : q' = q) (hL : L' = L)
    (h : ‖(∑ r ∈ Finset.range (y+1), (1 : DirichletCharacter ℂ q') r *
      (ArithmeticFunction.vonMangoldt r : ℝ))-(y : ℂ)‖ ≤ 6500*Real.sqrt y*(L' : ℝ)^2) :
    ‖(∑ r ∈ Finset.range (y+1), (1 : DirichletCharacter ℂ q) r *
      (ArithmeticFunction.vonMangoldt r : ℝ))-(y : ℂ)‖ ≤ 6500*Real.sqrt y*(L : ℝ)^2 := by
  subst q'
  subst L'
  exact h

/-- At either literal report cutoff, a passing finite principal grid
certifies the centered prime-power bound. -/
theorem principal_primePower_bound
    (q n₀ y D : ℕ) (hn : 100 ≤ n₀) (hy : y = n₀ ∨ y = 2*n₀)
    (hq : 0 < q) (hq₀ : q ≤ n₀) (hD : 0 < D)
    (hc : GridCertified q (reportJ q y) (reportL n₀) (reportJ q y+8) D) :
    ‖(∑ r ∈ Finset.range (y+1), (1 : DirichletCharacter ℂ q) r *
      (ArithmeticFunction.vonMangoldt r : ℝ))-(y : ℂ)‖ ≤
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
  have hq' : 0 < termValue qT e := by simpa only [hqR] using hq
  have hq₀' : termValue qT e ≤ n₀ := by simpa only [hqR] using hq₀
  have hJ' : termValue JT e = reportJ (termValue qT e) y := by
    simp only [JT,hqR,eval_numeral]
  have hR' : termValue RT e = termValue JT e+8 := by simp only [RT,JT,eval_numeral]
  have hD' : 0 < termValue DT e := by simpa only [DT,eval_numeral] using hD
  have hY' : termValue YT e = y+reportH y := eval_numeral _ _
  have hc' : GridCertified (termValue qT e) (termValue JT e) (termValue LT e)
      (termValue RT e) (termValue DT e) := by
    simpa only [qT,JT,LT,RT,DT,eval_numeral] using hc
  have h := report_primePower_bound qT JT LT RT DT YT e n₀ y hn hy hq' hq₀'
    hJ' hLR hR' hD' hY' hc'
  exact transport_primePower_bound hqR hLR h

/-- The exact bounded principal certificate at the report numerals. -/
noncomputable def principalReportGrid (q n₀ y D : ℕ) : Fm PTm 0 :=
  PrincipalRightGridFormula.gridFormula (num q) (num (reportJ q y)) (num (reportL n₀))
    (num (reportJ q y+8)) (num D)

/-- A closed object proof of the report grid supplies the Lean principal bound. -/
theorem principal_primePower_bound_of_gridProof
    (q n₀ y D : ℕ) (hn : 100 ≤ n₀) (hy : y = n₀ ∨ y = 2*n₀)
    (hq : 0 < q) (hq₀ : q ≤ n₀) (hD : 0 < D)
    (hc : ([] : List (Fm PTm 0)) ⊢[PRAAx] principalReportGrid q n₀ y D) :
    ‖(∑ r ∈ Finset.range (y+1), (1 : DirichletCharacter ℂ q) r *
      (ArithmeticFunction.vonMangoldt r : ℝ))-(y : ℂ)‖ ≤
      6500*Real.sqrt y*(reportL n₀ : ℝ)^2 := by
  let e : Fin 0 → ℕ := Fin.elim0
  have hread := PrincipalRightGridFormula.holds_gridFormula_iff (num q) (num (reportJ q y))
    (num (reportL n₀)) (num (reportJ q y+8)) (num D) e
    (by rwa [eval_numeral]) (by rw [eval_numeral]; exact Nat.succ_pos _) (by rwa [eval_numeral])
  have hcert := hread.1 (naturalTerms_sound hc e (by simp))
  simp only [eval_numeral] at hcert
  exact principal_primePower_bound q n₀ y D hn hy hq hq₀ hD hcert

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalOneSidedPrimeBound
