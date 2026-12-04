import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourPoleQuadrature
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightContourEulerComparison

/-! # Weighted analytic logarithmic-derivative comparison on a horizontal edge -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourEulerComparison

open MeasureTheory Set DirichletCharacter
open OneSidedHorizontalError (smoothingKernel)
open OneSidedSplitPolynomial (splitPolynomial eval_splitPolynomial split_logDeriv)
open RetainedHorizontalContourPoleQuadrature (kernelCap kernel_cap)
open QuarticTaylorApproximation (anchor innerRadius mem_inner_disk_of_rectangle)
open QuarticSplitDerivatives (derivative_error_of_entire_disk_approximation)
open QuarticSplitLogDerivative (derivativeCap norm_nonprincipal_derivative_le norm_quotient_difference_le)
open scoped Interval BigOperators

/-- Left-to-right integral on the horizontal edge at signed height `t`. -/
noncomputable def horizontalIntegral (y h : ℕ) (c t : ℝ) (g : ℝ → ℂ) : ℂ :=
  ∫ x in c..2, smoothingKernel y (y+h : ℕ) h ⟨x,t⟩*g x

/-- The sum of the poles of the split polynomial at the indicated height,
with one contribution for each occurrence in the indexed list. -/
noncomputable def horizontalPoles {ι : Type*} (s : Finset ι) (α : ι → ℂ) (t x : ℝ) : ℂ :=
  ∑ i ∈ s, ((⟨x,t⟩ : ℂ)-α i)⁻¹

/-- The analytic logarithmic derivative on the same horizontal line. -/
noncomputable def horizontalLogDerivative {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t x : ℝ) : ℂ :=
  deriv χ.LFunction ⟨x,t⟩/χ.LFunction ⟨x,t⟩

private theorem weighted_difference (K f g : ℝ → ℂ) (a b B E : ℝ)
    (hab : a ≤ b) (hB : 0 ≤ B) (hK : ContinuousOn K (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hcap : ∀ x ∈ Icc a b, ‖K x‖ ≤ B) (herr : ∀ x ∈ Icc a b, ‖f x-g x‖ ≤ E) :
    ‖(∫ x in a..b, K x*f x)-(∫ x in a..b, K x*g x)‖ ≤ (b-a)*B*E := by
  have hi : IntervalIntegrable (fun x => K x*f x) volume a b :=
    (hK.mul hf).intervalIntegrable_of_Icc hab
  have hj : IntervalIntegrable (fun x => K x*g x) volume a b :=
    (hK.mul hg).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_sub hi hj]
  have bound (x : ℝ) (hx : x ∈ Ι a b) : ‖K x*f x-K x*g x‖ ≤ B*E := by
    rw [uIoc_of_le hab] at hx
    rw [← mul_sub,norm_mul]
    exact mul_le_mul (hcap x ⟨hx.1.le,hx.2⟩) (herr x ⟨hx.1.le,hx.2⟩) (norm_nonneg _) hB
  exact (intervalIntegral.norm_integral_le_of_norm_le_const bound).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.2 hab)]; ring)

/-- On the horizontal line the clearance in the imaginary coordinate supplies
a uniform norm lower bound for the split polynomial. -/
theorem split_lower_of_clearance {ι : Type*} (s : Finset ι) (α : ι → ℂ)
    (lead : ℂ) (t η x : ℝ) (hη : 0 ≤ η) (hsep : ∀ i ∈ s, η ≤ |t-(α i).im|) :
    ‖lead‖*η^s.card ≤ ‖(splitPolynomial s α lead).eval ⟨x,t⟩‖ := by
  rw [eval_splitPolynomial,norm_mul,Complex.norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => hη) (fun i hi =>
    (hsep i hi).trans (Complex.abs_im_le_norm ((⟨x,t⟩ : ℂ)-α i)))

/-- On an edge inside the value/derivative domain, combine the actual
split-root clearance and the analytic L-function margin. -/
theorem horizontal_comparison_of_margins {q : ℕ} [NeZero q] {ι : Type*}
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (J y h : ℕ)
    (s : Finset ι) (α : ι → ℂ) (lead : ℂ)
    (hy : 0 < y) (hh : 0 < h) (c t η μ ε : ℝ)
    (hc₀ : 1/32 ≤ c) (hc₂ : c ≤ 2) (ht₀ : t ≠ 0) (htJ : |t| ≤ (J : ℝ)+8)
    (hη : 0 < η) (hsep : ∀ i ∈ s, η ≤ |t-(α i).im|)
    (hμ : 0 < μ)
    (hP : ∀ x ∈ Icc c 2, μ/2 ≤ ‖(splitPolynomial s α lead).eval ⟨x,t⟩‖)
    (hF : ∀ x ∈ Icc c 2, μ ≤ ‖χ.LFunction ⟨x,t⟩‖)
    (happrox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
      ‖(splitPolynomial s α lead).eval z-χ.LFunction z‖ ≤ ε) :
    ‖horizontalIntegral y h c t (horizontalPoles s α t)-
      horizontalIntegral y h c t (horizontalLogDerivative χ t)‖ ≤
      (2-c)*kernelCap y h t*(512*ε/μ+2*(derivativeCap q J : ℝ)*ε/μ^2) := by
  let P := splitPolynomial s α lead
  let z := fun x : ℝ => (⟨x,t⟩ : ℂ)
  let g := horizontalPoles s α t
  let f := horizontalLogDerivative χ t
  let K := fun x => smoothingKernel y (y+h : ℕ) h (z x)
  have hlead : lead ≠ 0 := by
    intro he
    have base := hP c ⟨le_rfl,hc₂⟩
    rw [eval_splitPolynomial,he,MulZeroClass.zero_mul,norm_zero] at base
    linarith
  have hno (x : ℝ) (i : ι) (hi : i ∈ s) : z x ≠ α i := by
    have hlo := hη.trans_le ((hsep i hi).trans (Complex.abs_im_le_norm (z x-α i)))
    exact sub_ne_zero.1 (norm_pos_iff.1 hlo)
  have hz : Continuous z :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hg : Continuous g := by
    change Continuous (fun x => ∑ i ∈ s, (z x-α i)⁻¹)
    exact continuous_finsetSum s fun i hi =>
      (hz.sub continuous_const).inv₀ (fun x => sub_ne_zero.2 (hno x i hi))
  have hf : ContinuousOn f (Icc c 2) := by
    have hmap : MapsTo z (Icc c 2) {w | χ.LFunction w ≠ 0} :=
      fun x hx => norm_pos_iff.1 (hμ.trans_le (hF x hx))
    have hNeg := (DirichletCharacter.continuousOn_neg_logDeriv_LFunction_of_nontriv hχ).comp
      hz.continuousOn hmap
    apply hNeg.neg.congr
    intro x _
    change f x = -((-deriv χ.LFunction (z x))/χ.LFunction (z x))
    rw [neg_div,neg_neg]
    rfl
  have hY : 0 < ((y+h : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left hy h
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hK : ContinuousOn K (Icc c 2) := by
    apply (QuarticTaylorContourResidues.smoothingKernel_right _ _ _ hy' hY hh').continuousOn.comp hz.continuousOn
    intro x hx
    change 0 < x
    linarith [hc₀.trans hx.1]
  have hcap (x : ℝ) (hx : x ∈ Icc c 2) : ‖K x‖ ≤ kernelCap y h t := kernel_cap y h hy t x ht₀ hx.2
  have herr (x : ℝ) (hx : x ∈ Icc c 2) :
      ‖g x-f x‖ ≤ 512*ε/μ+2*(derivativeCap q J : ℝ)*ε/μ^2 := by
    have hpole := split_logDeriv s α lead (z x) hlead (hno x)
    rw [logDeriv_apply,Polynomial.deriv] at hpole
    change P.derivative.eval (z x)/P.eval (z x) = g x at hpole
    rw [← hpole]
    have hx₀ : 1/32 ≤ (z x).re := hc₀.trans hx.1
    have hx₄ : (z x).re ≤ 4 := hx.2.trans (by norm_num)
    have hval := happrox (z x) (mem_inner_disk_of_rectangle J hx₀ hx₄ htJ)
    have hder := derivative_error_of_entire_disk_approximation J (differentiable_LFunction hχ)
      P happrox hx₀ hx₄ htJ
    have hB := norm_nonprincipal_derivative_le χ hχ J hx₀ hx₄ htJ
    exact (norm_quotient_difference_le _ _ _ _ hμ (hP x hx) (hF x hx) hval hder hB).trans_eq (by ring)
  exact weighted_difference K g f c 2 (kernelCap y h t)
    (512*ε/μ+2*(derivativeCap q J : ℝ)*ε/μ^2) hc₂ (by unfold kernelCap; positivity)
    hK hg.continuousOn hf hcap herr

/-- The analytic margin follows from the returned polynomial's actual
clearance if the disk error is smaller than the product lower bound.
The remaining L-function margin is the difference of the two quantities. -/
theorem horizontal_comparison_of_clearance_payment {q : ℕ} [NeZero q] {ι : Type*}
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (J y h : ℕ)
    (s : Finset ι) (α : ι → ℂ) (lead : ℂ)
    (hy : 0 < y) (hh : 0 < h) (c t η ε : ℝ)
    (hc₀ : 1/32 ≤ c) (hc₂ : c ≤ 2) (ht₀ : t ≠ 0) (htJ : |t| ≤ (J : ℝ)+8)
    (hη : 0 < η) (hsep : ∀ i ∈ s, η ≤ |t-(α i).im|) (hε : 0 ≤ ε)
    (hpay : ε < ‖lead‖*η^s.card)
    (happrox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
      ‖(splitPolynomial s α lead).eval z-χ.LFunction z‖ ≤ ε) :
    let μ := ‖lead‖*η^s.card-ε
    ‖horizontalIntegral y h c t (horizontalPoles s α t)-
      horizontalIntegral y h c t (horizontalLogDerivative χ t)‖ ≤
      (2-c)*kernelCap y h t*(512*ε/μ+2*(derivativeCap q J : ℝ)*ε/μ^2) := by
  let β := ‖lead‖*η^s.card
  let μ := β-ε
  have hμ : 0 < μ := sub_pos.2 hpay
  have hβ : μ/2 ≤ β := by dsimp only [μ] at *; linarith
  have hP (x : ℝ) (_ : x ∈ Icc c 2) : μ/2 ≤ ‖(splitPolynomial s α lead).eval ⟨x,t⟩‖ :=
    hβ.trans (split_lower_of_clearance s α lead t η x hη.le hsep)
  have hF (x : ℝ) (hx : x ∈ Icc c 2) : μ ≤ ‖χ.LFunction ⟨x,t⟩‖ := by
    let z : ℂ := ⟨x,t⟩
    have hval := happrox z (mem_inner_disk_of_rectangle J (hc₀.trans hx.1)
      (hx.2.trans (by norm_num)) htJ)
    have hnor := norm_sub_norm_le ((splitPolynomial s α lead).eval z) (χ.LFunction z)
    have hpol := split_lower_of_clearance s α lead t η x hη.le hsep
    change μ ≤ ‖χ.LFunction z‖
    dsimp only [μ,β]
    linarith only [hpol,hnor,hval]
  exact horizontal_comparison_of_margins χ hχ J y h s α lead hy hh c t η μ ε
    hc₀ hc₂ ht₀ htJ hη hsep hμ hP hF happrox


/-- A separate analytic margin pays both denominators if the disk
approximation error is at most half the margin. -/
theorem horizontal_comparison_of_analytic_margin {q : ℕ} [NeZero q] {ι : Type*}
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (J y h : ℕ)
    (s : Finset ι) (α : ι → ℂ) (lead : ℂ)
    (hy : 0 < y) (hh : 0 < h) (c t η μ ε : ℝ)
    (hc₀ : 1/32 ≤ c) (hc₂ : c ≤ 2) (ht₀ : t ≠ 0) (htJ : |t| ≤ (J : ℝ)+8)
    (hη : 0 < η) (hsep : ∀ i ∈ s, η ≤ |t-(α i).im|)
    (hμ : 0 < μ) (hsmall : ε ≤ μ/2)
    (hF : ∀ x ∈ Icc c 2, μ ≤ ‖χ.LFunction ⟨x,t⟩‖)
    (happrox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
      ‖(splitPolynomial s α lead).eval z-χ.LFunction z‖ ≤ ε) :
    ‖horizontalIntegral y h c t (horizontalPoles s α t)-
      horizontalIntegral y h c t (horizontalLogDerivative χ t)‖ ≤
      (2-c)*kernelCap y h t*(512*ε/μ+2*(derivativeCap q J : ℝ)*ε/μ^2) := by
  have hP (x : ℝ) (hx : x ∈ Icc c 2) : μ/2 ≤ ‖(splitPolynomial s α lead).eval ⟨x,t⟩‖ := by
    let z : ℂ := ⟨x,t⟩
    have hval := happrox z (mem_inner_disk_of_rectangle J (hc₀.trans hx.1)
      (hx.2.trans (by norm_num)) htJ)
    have hnor := norm_sub_norm_le (χ.LFunction z) ((splitPolynomial s α lead).eval z)
    rw [norm_sub_rev (χ.LFunction z) _] at hnor
    exact (show μ/2 ≤ ‖(splitPolynomial s α lead).eval z‖ by linarith only [hF x hx,hnor,hval,hsmall])
  exact horizontal_comparison_of_margins χ hχ J y h s α lead hy hh c t η μ ε
    hc₀ hc₂ ht₀ htJ hη hsep hμ hP hF happrox

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open GeneratedExponentTables (block)
open NonprincipalExponentCoefficient (TableMatches)
open NonprincipalExponentTaylorSplit (roots leading)
open NonprincipalExponentTaylorDiskError (reportPolynomial_error)
open RetainedRightContourEulerComparison (reportPolynomial_translated)

variable {n : ℕ}

private theorem retained_split_disk_error (q ordinal J k : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hrows : let T := entry (block q) ordinal
      0 < termValue (fstT T) e ∧ TableMatches (sndT T) q (fstT T) e χ)
    (hk : 2 ≤ termValue k e) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let s := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e+(anchor (termValue J e) : ℂ)
    let lead := readGaussian (leading (sndT T) q (fstT T) J k) e
    ∀ z, ‖z-(anchor (termValue J e) : ℂ)‖ ≤ innerRadius (termValue J e) →
      ‖(splitPolynomial s α lead).eval z-χ.LFunction z‖ ≤ (1/2 : ℝ)^(termValue k e) := by
  let T := entry (block q) ordinal
  dsimp only
  intro z hz
  rw [← reportPolynomial_translated (sndT T) q (fstT T) J k e]
  exact reportPolynomial_error (sndT T) q (fstT T) J k e χ hχ hrows.1 hrows.2 hk hz

/-- The matched retained character and its exact returned roots on the
selected horizontal segment with a supplied analytic margin. -/
theorem retained_horizontal_comparison_of_margin (q ordinal J k : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hrows : let T := entry (block q) ordinal
      0 < termValue (fstT T) e ∧ TableMatches (sndT T) q (fstT T) e χ)
    (hk : 2 ≤ termValue k e) (y h : ℕ) (hy : 0 < y) (hh : 0 < h)
    (c t η μ : ℝ) (hc₀ : 1/32 ≤ c) (hc₂ : c ≤ 2) (ht₀ : t ≠ 0)
    (htJ : |t| ≤ (termValue J e : ℝ)+8) (hη : 0 < η)
    (hsep : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      ∀ i < termValue (length R) e, η ≤ |t-(readGaussian (entry R (num i)) e).im|)
    (hμ : 0 < μ) (hsmall : (1/2 : ℝ)^(termValue k e) ≤ μ/2)
    (hF : ∀ x ∈ Icc c 2, μ ≤ ‖χ.LFunction ⟨x,t⟩‖) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let s := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e+(anchor (termValue J e) : ℂ)
    let ε := (1/2 : ℝ)^(termValue k e)
    ‖horizontalIntegral y h c t (horizontalPoles s α t)-
      horizontalIntegral y h c t (horizontalLogDerivative χ t)‖ ≤
      (2-c)*kernelCap y h t*(512*ε/μ+2*(derivativeCap (termValue q e) (termValue J e) : ℝ)*ε/μ^2) := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let s := Finset.range (termValue (length R) e)
  let α := fun i => readGaussian (entry R (num i)) e+(anchor (termValue J e) : ℂ)
  let lead := readGaussian (leading (sndT T) q (fstT T) J k) e
  have clear (i : ℕ) (hi : i ∈ s) : η ≤ |t-(α i).im| := by
    simpa only [α,Complex.add_im,Complex.natCast_im,_root_.add_zero] using hsep i (Finset.mem_range.1 hi)
  exact horizontal_comparison_of_analytic_margin χ hχ (termValue J e) y h s α lead
    hy hh c t η μ _ hc₀ hc₂ ht₀ htJ hη clear hμ hsmall hF
      (retained_split_disk_error q ordinal J k e χ hχ hrows hk)

/-- Clearance of the actual returned root list supplies an analytic
margin after payment by the exact scheduled Taylor disk precision. -/
theorem retained_horizontal_comparison_of_clearance_payment (q ordinal J k : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hrows : let T := entry (block q) ordinal
      0 < termValue (fstT T) e ∧ TableMatches (sndT T) q (fstT T) e χ)
    (hk : 2 ≤ termValue k e) (y h : ℕ) (hy : 0 < y) (hh : 0 < h)
    (c t η : ℝ) (hc₀ : 1/32 ≤ c) (hc₂ : c ≤ 2) (ht₀ : t ≠ 0)
    (htJ : |t| ≤ (termValue J e : ℝ)+8) (hη : 0 < η)
    (hsep : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      ∀ i < termValue (length R) e, η ≤ |t-(readGaussian (entry R (num i)) e).im|)
    (hpay : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      (1/2 : ℝ)^(termValue k e) <
        ‖readGaussian (leading (sndT T) q (fstT T) J k) e‖*η^(termValue (length R) e)) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let s := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e+(anchor (termValue J e) : ℂ)
    let lead := readGaussian (leading (sndT T) q (fstT T) J k) e
    let ε := (1/2 : ℝ)^(termValue k e)
    let μ := ‖lead‖*η^(termValue (length R) e)-ε
    ‖horizontalIntegral y h c t (horizontalPoles s α t)-
      horizontalIntegral y h c t (horizontalLogDerivative χ t)‖ ≤
      (2-c)*kernelCap y h t*(512*ε/μ+2*(derivativeCap (termValue q e) (termValue J e) : ℝ)*ε/μ^2) := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let s := Finset.range (termValue (length R) e)
  let α := fun i => readGaussian (entry R (num i)) e+(anchor (termValue J e) : ℂ)
  let lead := readGaussian (leading (sndT T) q (fstT T) J k) e
  let ε := (1/2 : ℝ)^(termValue k e)
  have clear (i : ℕ) (hi : i ∈ s) : η ≤ |t-(α i).im| := by
    simpa only [α,Complex.add_im,Complex.natCast_im,_root_.add_zero] using hsep i (Finset.mem_range.1 hi)
  have pay : ε < ‖lead‖*η^s.card := by simpa only [s,Finset.card_range] using hpay
  have comparison := horizontal_comparison_of_clearance_payment χ hχ (termValue J e) y h s α lead
    hy hh c t η ε hc₀ hc₂ ht₀ htJ hη clear (by positivity) pay
      (retained_split_disk_error q ordinal J k e χ hχ hrows hk)
  simpa only [s,Finset.card_range] using comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourEulerComparison
