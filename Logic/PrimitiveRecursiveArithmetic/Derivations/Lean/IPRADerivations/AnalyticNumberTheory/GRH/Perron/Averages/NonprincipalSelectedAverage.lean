import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentRightBox
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticContourInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticTaylorRightContour
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedSelectedAverage

/-!
# The nonprincipal average on the selected report rectangle

One split polynomial with the scheduled disk error supplies the selected
lines, the comparison on the fourth edge, and the centered principal
prime-power average with the original contour charges.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalSelectedAverage

open_ipra
open Complex DirichletCharacter Metric Set Polynomial
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open scoped BigOperators Interval
open QuarticTaylorApproximation (anchor innerRadius left_disk_mem_inner_disk)
open QuarticTaylorContour (bins bottom weight cutoff_lt_two)
open NonprincipalExponentCoefficient (TableMatches)
open NonprincipalExponentRightBox (GridCertified log_derivative_error_of_certified_box)
open QuadraticTaylorRightContour (precision read_precision)
open QuarticSplitLogDerivative (comparisonPrecision comparisonCost comparison_payment)
open OneSidedRightEdgeError (rightErrorStage right_error_of_pointwise)
open OneSidedRectangleIntegral (rectIntegral)
open OneSidedSelectedAverage (selected_smoothed_average_bound)
open QuarticTaylorContourResidues (split_report_signed_residues)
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

/-- The selected contour gives the actual nonprincipal smoothed average. -/
theorem selected_average
    (s : Finset ℕ) (α : ℕ → ℂ) (lead : ℂ) (C q h J L rightHeight D Y : PTm n)
    (e : Fin n → ℕ) (y H : ℕ) [NeZero (termValue q e)]
    (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : TableMatches C q h e χ)
    (hy : 1 ≤ y) (hH : 1 ≤ H) (hY : termValue Y e = y+H)
    (hL : 0 < termValue L e) (hD : 0 < termValue D e) (hJ : 1 ≤ termValue J e)
    (hlo : termValue J e+1 ≤ termValue rightHeight e)
    (hhi : termValue rightHeight e ≤ termValue J e+8)
    (hheight : 10^6*((termValue q e : ℝ)+20)^2*((termValue Y e : ℝ)+1)^3 ≤ (termValue J e : ℝ))
    (hc : GridCertified C q h J L rightHeight D e)
    (hApprox : ∀ z, ‖z-(anchor (termValue J e) : ℂ)‖ ≤ innerRadius (termValue J e) →
      ‖(splitPolynomial s α lead).eval z-χ.LFunction z‖ ≤
        (1/2 : ℝ)^(termValue (precision q J D (rightErrorStage J Y)) e)) :
    let jMax := termValue J e
    let N := meshDivisions s.card jMax (termValue Y e)
    let M := horizontalDivisions s.card
    let K := smoothingKernel y (termValue Y e) H
    ∃ a ≤ N, ∃ b ≤ M,
      let c := abscissa N a
      let T := height jMax M b
      c ∈ Icc (1/4 : ℝ) (3/8) ∧ T ∈ Icc (jMax : ℝ) ((jMax : ℝ)+1) ∧
      (∀ i ∈ s, c ≤ (α i).re → (α i).re ≤ 2 → |(α i).im| ≤ T → (α i).re < left (termValue L e)) ∧
      (∀ t : ℝ, (splitPolynomial s α lead).eval ⟨c,t⟩ ≠ 0) ∧
      (∀ i ∈ s, safetyRadius s.card < |T-(α i).im| ∧ safetyRadius s.card < |-T-(α i).im|) ∧
      (∑ v ∈ bins jMax, weight H v.1*(∫ t in bottom v..(bottom v+1), ‖phi s α lead 0 ⟨c,t⟩‖)) ≤
        2800*(∑ v ∈ bins jMax, weight H v.1*Real.log (1600*(termValue q e : ℝ)*(v.1+8)^2)) ∧
      ‖(∫ v : ℝ in (y : ℝ)..(termValue Y e : ℝ), finitePrimePowerStep χ (termValue Y e) v)/(H : ℂ)‖ ≤
        (∑ i ∈ crossed s α c 2 (-T) T, ‖K (α i)‖)+
          (‖∫ t in -T..T, phi s α lead 0 ⟨c,t⟩*K ⟨c,t⟩‖+2)/(2*Real.pi) := by
  let jMax := termValue J e
  let N := meshDivisions s.card jMax (termValue Y e)
  let M := horizontalDivisions s.card
  let P := splitPolynomial s α lead
  let k := precision q J D (rightErrorStage J Y)
  have hk' := read_precision q J D (rightErrorStage J Y) e
  have hk : 3 ≤ termValue k e := by unfold k; rw [hk',comparisonPrecision]; omega
  have hsmall : (1/2 : ℝ)^(termValue k e) ≤ 1/8 :=
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hk).trans_eq (by norm_num)
  have hq : 0 < termValue q e := Nat.pos_of_ne_zero (NeZero.ne _)
  have hinputs (j : ℕ) (hj : j ≤ jMax) (c : ℂ) (hcre : c.re = 2) (hcim : |c.im| ≤ (j : ℝ)+1/2) :
      (∀ z ∈ sphere c (63/32), ‖P.eval z‖ ≤ 200*(termValue q e : ℝ)*(j+8)^2) ∧
        (1/8 : ℝ) ≤ ‖P.eval c‖ := by
    refine NonprincipalApproximantDiskBounds.approximant_disk_inputs χ hχ j P c hcre hcim ?_
    intro z hz
    have hj' : (j : ℝ) ≤ jMax := by exact_mod_cast hj
    exact (hApprox z (left_disk_mem_inner_disk jMax hcre (hcim.trans (by linarith)) hz)).trans hsmall
  obtain ⟨a,ha,b,hb,hc',hT,hls,hhs,hlcost,hhcost⟩ :=
    QuadraticContourInputs.select_lines_from_disk_inputs s α lead 0 (termValue q e) jMax H
      (termValue Y e) hq hJ (by simp) hinputs
  let c := abscissa N a
  let T := height jMax M b
  have hheight' : T ≤ (termValue rightHeight e : ℝ) := hT.2.trans (by exact_mod_cast hlo)
  have hcmp {z : ℂ} (hz : InBox (termValue L e) (termValue rightHeight e) z) :
      1/(4*(termValue D e : ℝ)) ≤ ‖P.eval z‖ ∧
        ‖P.derivative.eval z/P.eval z-deriv χ.LFunction z/χ.LFunction z‖ ≤
          (1/2 : ℝ)^(termValue (rightErrorStage J Y) e) := by
    have hpay := comparison_payment (termValue q e) (termValue J e) (termValue D e)
      (termValue (rightErrorStage J Y) e) hD
    have hε : (1/2 : ℝ)^(termValue k e) ≤ 1/(4*(termValue D e : ℝ)) := by
      unfold k; rw [hk']; exact hpay.1
    obtain ⟨hm,he⟩ := log_derivative_error_of_certified_box C q h J L rightHeight D e χ hχ hh hrows
      hL hD hhi hc P hε hApprox hz
    refine ⟨hm,he.trans ?_⟩
    have h := hpay.2
    unfold comparisonCost at h
    push_cast at h
    simpa only [k,hk'] using h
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
  have hrightP (t : ℝ) (ht : |t| ≤ T) : P.eval ⟨2,t⟩ ≠ 0 := hmargin _ (hb₂ t (ht.trans hheight'))
  have hsep (i : ℕ) (hi : i ∈ s) : T ≠ (α i).im ∧ -T ≠ (α i).im :=
    ⟨sub_ne_zero.1 (abs_pos.1 ((safetyRadius_pos _).trans (hhs i hi).1)),
      sub_ne_zero.1 (abs_pos.1 ((safetyRadius_pos _).trans (hhs i hi).2))⟩
  let K := smoothingKernel y (termValue Y e) H
  let F := χ.LFunction
  let f := fun t : ℝ => K (eulerPoint t)*(-deriv F (eulerPoint t)/F (eulerPoint t))
  let g := fun z : ℂ => phi s α lead 0 z*K z
  let res := ∑ i ∈ crossed s α c 2 (-T) T, K (α i)
  have hJ' : (1 : ℝ) ≤ jMax := by exact_mod_cast hJ
  have hT₀ : 0 ≤ T := zero_le_one.trans (hJ'.trans hT.1)
  have hyY : y ≤ termValue Y e := by omega
  have hy₀ : (0 : ℝ) < y := by exact_mod_cast Nat.pos_of_ne_zero (by omega : y ≠ 0)
  have hY₀ : (0 : ℝ) < termValue Y e := hy₀.trans_le (by exact_mod_cast hyY)
  have hh' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hh₀ : (0 : ℝ) < H := zero_lt_one.trans_le hh'
  have hY' : (termValue Y e : ℝ) = (y : ℝ)+(H : ℝ) := by exact_mod_cast hY
  have hc₂ : c ≤ 2 := by linarith [hc'.2]
  have hsign : rectIntegral g c 2 (-T) T = -((2 : ℂ)*Real.pi*I)*res :=
    split_report_signed_residues s α lead hc' hT₀ hy₀ hY₀ hh₀ hleft
      (fun x => ⟨hhoriz x T (fun i hi => (hhs i hi).1),hhoriz x (-T) (fun i hi => (hhs i hi).2)⟩) hrightP
  have hrerr : ‖∫ t in -T..T, g (eulerPoint t)-f t‖ < 1 := by
    have he (t : ℝ) : g (eulerPoint t)-f t =
        (phi s α lead 0 (eulerPoint t)+deriv F (eulerPoint t)/F (eulerPoint t))*K (eulerPoint t) := by
      dsimp only [g,f]
      simp only [div_eq_mul_inv]
      ring
    simp_rw [he]
    refine right_error_of_pointwise J Y e hy₀ hh₀ hY' hT₀ hT.2
      (fun z => phi s α lead 0 z+deriv F z/F z) ?_
    intro t ht
    have heuler : eulerPoint t = ⟨2,t⟩ := Complex.ext (eulerPoint_re t) (eulerPoint_im t)
    have hφ : phi s α lead 0 (eulerPoint t) = -(P.derivative.eval (eulerPoint t)/P.eval (eulerPoint t)) := by
      rw [phi,zero_div,AddZeroClass.add_zero,logDeriv_apply]
      change -(deriv (fun z => P.eval z) (eulerPoint t)/P.eval (eulerPoint t)) = _
      rw [Polynomial.deriv]
    rw [hφ,neg_add_eq_sub,norm_sub_rev,heuler]
    exact (hcmp (hb₂ t (ht.trans hheight'))).2
  have haverage := selected_smoothed_average_bound χ hχ s α lead hlead y (termValue Y e) H hy hyY
    hh' hJ' hT.1 hc'.1 hc₂ hheight hsep hhcost hrightP hsign hrerr
  refine ⟨a,ha,b,hb,hc',hT,?_,hleft,hhs,hlcost,haverage⟩
  intro i hi _ hr ht
  apply _root_.lt_of_not_ge
  intro hre
  have hz : InBox (termValue L e) (termValue rightHeight e) (α i) :=
    ⟨hre,hr.trans (by norm_num),ht.trans hheight'⟩
  apply hmargin _ hz
  dsimp only [P]
  rw [eval_splitPolynomial,Finset.prod_eq_zero hi (_root_.sub_self _),MulZeroClass.mul_zero]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalSelectedAverage
