import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.PrincipalContourInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightPrecision

/-!
# The centered principal average on the selected report rectangle

One split polynomial with the scheduled disk error supplies the selected
lines, the comparison on the fourth edge, and the centered principal
prime-power average with the original contour charges.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalSelectedAverage

open_ipra
open Complex DirichletCharacter Metric Set Polynomial
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open scoped BigOperators Interval
open QuarticTaylorApproximation (anchor innerRadius)
open QuarticTaylorContour (bins bottom weight cutoff_lt_two)
open PrincipalRightRationalGrid (GridCertified)
open PrincipalRightPrecision (precision precision_ge_three scheduled_log_derivative)
open PrincipalContourInputs (select_principal_lines principal_right_payment)
open OneSidedRightEdgeError (rightErrorStage)
open OneSidedPrincipalAverageBudget (principal_centered_average_bound)
open OneSidedRectangleIntegral (boundary)
open OneSidedRectangleResidues (crossed)
open OneSidedSplitPolynomial (splitPolynomial eval_splitPolynomial)
open OneSidedLocalMajorant (phi)
open OneSidedLeftMesh (abscissa meshDivisions safetyRadius safetyRadius_pos)
open OneSidedHorizontalMesh (height horizontalDivisions)
open OneSidedHorizontalError (smoothingKernel)
open OneSidedPerronInversion (eulerPoint eulerPoint_re eulerPoint_im)
open OneSidedPrimeAverage (finitePrimePowerStep)
open ComplexQuarticBoxCover (InBox left)

variable {n : ℕ}

/-- The selected contour gives the actual principal average centered at `y + H / 2`. -/
theorem selected_centered_average {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (α : ι → ℂ) (lead : ℂ) (q J L rightHeight D Y : PTm n)
    (e : Fin n → ℕ) (y H : ℕ) [NeZero (termValue q e)]
    (hy : 1 ≤ y) (hH : 1 ≤ H) (hY : termValue Y e = y+H)
    (hL : 0 < termValue L e) (hD : 0 < termValue D e) (hJ : 1 ≤ termValue J e)
    (hlo : termValue J e+1 ≤ termValue rightHeight e)
    (hhi : termValue rightHeight e ≤ termValue J e+8)
    (hheight : 10^6*((termValue q e : ℝ)+20)^2*((termValue Y e : ℝ)+1)^3 ≤ (termValue J e : ℝ))
    (hc : GridCertified (termValue q e) (termValue J e) (termValue L e) (termValue rightHeight e) (termValue D e))
    (hApprox : ∀ z, ‖z-(anchor (termValue J e) : ℂ)‖ ≤ innerRadius (termValue J e) →
      ‖(splitPolynomial s α lead).eval z-LFunctionTrivChar₁ (termValue q e) z‖ ≤
        (1/2 : ℝ)^(termValue (precision q J D (rightErrorStage J Y)) e)) :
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
  let jMax := termValue J e
  let N := meshDivisions s.card jMax (termValue Y e)
  let M := horizontalDivisions s.card
  let P := splitPolynomial s α lead
  let k := precision q J D (rightErrorStage J Y)
  have hk : 3 ≤ termValue k e := precision_ge_three q J D (rightErrorStage J Y) e
  have hsmall : (1/2 : ℝ)^(termValue k e) ≤ 1/8 :=
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hk).trans_eq (by norm_num)
  obtain ⟨a,ha,b,hb,hc',hT,hls,hhs,hlcost,hhcost⟩ :=
    select_principal_lines s α lead (termValue q e) jMax H (termValue Y e) hJ
      (fun z hz => (hApprox z hz).trans hsmall)
  let c := abscissa N a
  let T := height jMax M b
  have hheight' : T ≤ (termValue rightHeight e : ℝ) := hT.2.trans (by exact_mod_cast hlo)
  have hcmp {z : ℂ} (hz : InBox (termValue L e) (termValue rightHeight e) z) :=
    scheduled_log_derivative q J L rightHeight D (rightErrorStage J Y) e hL hD hhi hc P hApprox hz
  have hb₂ (t : ℝ) (ht : |t| ≤ (termValue rightHeight e : ℝ)) :
      InBox (termValue L e) (termValue rightHeight e) ⟨2,t⟩ :=
    ⟨(cutoff_lt_two _ hL).le,by norm_num,ht⟩
  have hmargin (z : ℂ) (hz : InBox (termValue L e) (termValue rightHeight e) z) : P.eval z ≠ 0 := by
    intro he
    have hm := (hcmp hz).1
    rw [he,norm_zero] at hm
    have hd : (0 : ℝ) < termValue D e := Nat.cast_pos.2 hD
    exact (not_le_of_gt (one_div_pos.2 (mul_pos (by norm_num) hd))) hm
  have hlead : lead ≠ 0 := by
    intro he
    have hn := hmargin ⟨2,0⟩ (hb₂ 0 (by simp [Nat.cast_nonneg]))
    apply hn
    dsimp only [P]
    rw [eval_splitPolynomial,he,MulZeroClass.zero_mul]
  have hn {z : ℂ} (hno : ∀ i ∈ s, z ≠ α i) : P.eval z ≠ 0 := by
    dsimp only [P]
    rw [eval_splitPolynomial]
    exact mul_ne_zero hlead (Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 (hno i hi))
  have hleft (t : ℝ) : P.eval ⟨c,t⟩ ≠ 0 := by
    refine hn (fun i hi he => ?_)
    have h := (safetyRadius_pos s.card).trans (hls i hi)
    have hre : c = (α i).re := congrArg Complex.re he
    change 0 < |c-(α i).re| at h
    rw [hre,_root_.sub_self,abs_zero] at h
    exact (_root_.lt_irrefl (0 : ℝ)) h
  have hhoriz (x : ℝ) (t : ℝ) (hsep : ∀ i ∈ s, safetyRadius s.card < |t-(α i).im|) :
      P.eval ⟨x,t⟩ ≠ 0 := by
    refine hn (fun i hi he => ?_)
    have h := (safetyRadius_pos s.card).trans (hsep i hi)
    have him : t = (α i).im := congrArg Complex.im he
    rw [him,_root_.sub_self,abs_zero] at h
    exact (_root_.lt_irrefl (0 : ℝ)) h
  have hP : ∀ z ∈ boundary c 2 (-T) T, P.eval z ≠ 0 := by
    intro z hz
    simp only [boundary,mem_union,mem_reProdIm,mem_insert_iff,mem_singleton_iff] at hz
    have he : (⟨z.re,z.im⟩ : ℂ) = z := Complex.ext rfl rfl
    rw [← he]
    rcases hz with ⟨_,hbot | htop⟩ | ⟨hL' | hR,him⟩
    · rw [hbot]
      exact hhoriz z.re (-T) (fun i hi => (hhs i hi).2)
    · rw [htop]
      exact hhoriz z.re T (fun i hi => (hhs i hi).1)
    · rw [hL']; exact hleft z.im
    · rw [hR]
      exact hmargin _ (hb₂ _ ((abs_le.2 him).trans hheight'))
  have hsep (i : ι) (hi : i ∈ s) : T ≠ (α i).im ∧ -T ≠ (α i).im :=
    ⟨sub_ne_zero.1 (abs_pos.1 ((safetyRadius_pos _).trans (hhs i hi).1)),
      sub_ne_zero.1 (abs_pos.1 ((safetyRadius_pos _).trans (hhs i hi).2))⟩
  have hm (t : ℝ) (ht : |t| ≤ T) := (hcmp (hb₂ t (ht.trans hheight'))).2
  have heuler (t : ℝ) : eulerPoint t = ⟨2,t⟩ := Complex.ext (eulerPoint_re t) (eulerPoint_im t)
  have hJ' : (1 : ℝ) ≤ jMax := by exact_mod_cast hJ
  have hY' : (termValue Y e : ℝ) = ((y+H : ℕ) : ℝ) := by exact_mod_cast hY
  have hscale : 10^6*((termValue q e : ℝ)+20)^2*(((y+H : ℕ) : ℝ)+1)^3 ≤ (jMax : ℝ) := by
    rw [← hY']; exact hheight
  have hpay := principal_right_payment J Y e hT.2
  rw [hY'] at hpay
  have haverage := principal_centered_average_bound (termValue q e) s α lead y H hy hH
    hJ' hT.1 hc' hscale hsep hhcost hP (fun t ht => by simpa only [heuler] using hm t ht) hpay
  rw [← hY] at haverage
  refine ⟨a,ha,b,hb,hc',hT,?_,hleft,hhs,hlcost,haverage⟩
  intro i hi _ hr ht
  apply _root_.lt_of_not_ge
  intro hre
  have hz : InBox (termValue L e) (termValue rightHeight e) (α i) :=
    ⟨hre,hr.trans (by norm_num),ht.trans hheight'⟩
  apply hmargin _ hz
  dsimp only [P]
  rw [eval_splitPolynomial,Finset.prod_eq_zero hi (_root_.sub_self _),MulZeroClass.mul_zero]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalSelectedAverage
