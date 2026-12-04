import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedSelectedAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticTaylorContour
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticRightEdgeError

/-!
# Smoothed quadratic prime-power bound on the selected report rectangle

The literal split provides one common rectangle, including the charged
left side and crossed zeros. The checked Euler comparison and kernel
identity pay the remaining smoothed contour errors.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticTaylorSmoothedBound

open_ipra
open Complex Set
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open QuadraticTaylorSplit (reportRoots leading reportPolynomial)
open QuadraticTaylorRightContour (precision)
open QuadraticTaylorContour (report_contour)
open QuadraticCharacterReading (character character_ne_principal)
open QuadraticRightBoxGrid (GridCertified)
open QuadraticRightEdgeError (report_right_error)
open QuarticTaylorContour (weight bins bottom)
open QuarticTaylorContourResidues (split_report_signed_residues)
open OneSidedLeftMesh (abscissa meshDivisions safetyRadius safetyRadius_pos)
open OneSidedHorizontalMesh (height horizontalDivisions)
open OneSidedLocalMajorant (phi)
open OneSidedSplitPolynomial (eval_splitPolynomial)
open OneSidedRectangleResidues (crossed)
open OneSidedHorizontalError (smoothingKernel)
open OneSidedPerronInversion (eulerPoint)
open OneSidedPrimeAverage (finitePrimePowerStep)
open OneSidedRightEdgeError (rightErrorStage)
open OneSidedSelectedAverage (selected_smoothed_average_bound)
open scoped Interval BigOperators

variable {n : ℕ}

/-- The exact smoothed prime average on the report's selected rectangle,
with the left side and crossed roots still displayed as finite charges. -/
theorem report_smoothed_average_bound
    (q J L rightHeight D Y : PTm n) (e : Fin n → ℕ) (y H : ℕ)
    (hy : 1 ≤ y) (hH : 1 ≤ H) (hY : termValue Y e = y+H)
    (hq : Nat.Prime (termValue q e)) (hq₂ : termValue q e ≠ 2) (hL : 0 < termValue L e)
    (hD : 0 < termValue D e) (hJ : 1 ≤ termValue J e)
    (hlo : termValue J e+1 ≤ termValue rightHeight e)
    (hhi : termValue rightHeight e ≤ termValue J e+8)
    (hheight : 10^6*((termValue q e : ℝ)+20)^2*((termValue Y e : ℝ)+1)^3 ≤
      (termValue J e : ℝ))
    (hc : GridCertified (termValue q e) (termValue J e) (termValue L e) (termValue rightHeight e)
      (termValue D e)) :
    letI : NeZero (termValue q e) := ⟨hq.ne_zero⟩
    let s := rightErrorStage J Y
    let k := precision q J D s
    let R := reportRoots q J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e
    let lead := readGaussian (leading q J k) e
    let χ := character (termValue q e) hq
    let K := smoothingKernel y (termValue Y e) H
    let jMax := termValue J e
    let N := meshDivisions ids.card jMax (termValue Y e)
    let M := horizontalDivisions ids.card
    ∃ a ≤ N, ∃ b ≤ M,
      let c := abscissa N a
      let T := height jMax M b
      c ∈ Icc (1/4 : ℝ) (3/8) ∧ T ∈ Icc (jMax : ℝ) ((jMax : ℝ)+1) ∧
      (∀ i ∈ ids, c ≤ (α i).re → (α i).re ≤ 2 → |(α i).im| ≤ T →
        (α i).re < ComplexQuarticBoxCover.left (termValue L e)) ∧
      (∀ t : ℝ, (reportPolynomial q J k e).eval ⟨c,t⟩ ≠ 0) ∧
      (∀ i ∈ ids, safetyRadius ids.card < |T-(α i).im| ∧ safetyRadius ids.card < |-T-(α i).im|) ∧
      (∑ v ∈ bins jMax, weight H v.1*(∫ t in bottom v..(bottom v+1), ‖phi ids α lead 0 ⟨c,t⟩‖)) ≤
        2800*(∑ v ∈ bins jMax, weight H v.1*
          Real.log (1600*(termValue q e : ℝ)*(v.1+8)^2)) ∧
      ‖(∫ v : ℝ in (y : ℝ)..(termValue Y e : ℝ), finitePrimePowerStep χ (termValue Y e) v)/(H : ℂ)‖ ≤
        (∑ i ∈ crossed ids α c 2 (-T) T, ‖K (α i)‖)+
          (‖∫ t in -T..T, phi ids α lead 0 ⟨c,t⟩*K ⟨c,t⟩‖+2)/(2*Real.pi) := by
  letI : NeZero (termValue q e) := ⟨hq.ne_zero⟩
  let s := rightErrorStage J Y
  let k := precision q J D s
  let R := reportRoots q J k
  let ids := Finset.range (termValue (length R) e)
  let α := fun i => readGaussian (entry R (num i)) e
  let lead := readGaussian (leading q J k) e
  let P := reportPolynomial q J k e
  let χ := character (termValue q e) hq
  let F := χ.LFunction
  let K := smoothingKernel y (termValue Y e) H
  let jMax := termValue J e
  let N := meshDivisions ids.card jMax (termValue Y e)
  let M := horizontalDivisions ids.card
  have hχ : χ ≠ 1 := character_ne_principal _ hq hq₂
  have hyY : y ≤ termValue Y e := by omega
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hh' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hY' : (termValue Y e : ℝ) = (y : ℝ)+H := by exact_mod_cast hY
  have hyY' : (y : ℝ) ≤ termValue Y e := by exact_mod_cast hyY
  have hy₀ : (0 : ℝ) < y := zero_lt_one.trans_le hy'
  have hY₀ : (0 : ℝ) < termValue Y e := hy₀.trans_le hyY'
  have hh₀ : (0 : ℝ) < H := zero_lt_one.trans_le hh'
  obtain ⟨a,ha,b,hb,hc',hT,_,hhs,hleft,hhoriz,hright,hcut,hleft_cost,hhoriz_cost⟩ :=
    report_contour q J L rightHeight D s e H (termValue Y e) hq hq₂ hL hD hJ hlo hhi hc
  let c := abscissa N a
  let T := height jMax M b
  let f := fun t : ℝ => K (eulerPoint t)*(-deriv F (eulerPoint t)/F (eulerPoint t))
  let g := fun z : ℂ => phi ids α lead 0 z*K z
  let res := ∑ i ∈ crossed ids α c 2 (-T) T, K (α i)
  have hT₀ : 0 ≤ T := (Nat.cast_nonneg (α := ℝ) jMax).trans hT.1
  have hTJ : T ≤ (termValue J e : ℝ)+1 := hT.2
  have hTH : T ≤ (termValue rightHeight e : ℝ) := hTJ.trans (by exact_mod_cast hlo)
  have hc₂ : c ≤ 2 := by linarith [hc'.2]
  have hrightP (t : ℝ) (ht : |t| ≤ T) : P.eval ⟨2,t⟩ ≠ 0 := by
    intro heq
    have hmgn := (hright t ht).1
    change 1/(4*(termValue D e : ℝ)) ≤ ‖P.eval ⟨2,t⟩‖ at hmgn
    rw [heq,norm_zero] at hmgn
    have hd : (0 : ℝ) < termValue D e := by exact_mod_cast hD
    exact (not_le_of_gt (one_div_pos.2 (mul_pos (by norm_num) hd))) hmgn
  have hsign : OneSidedRectangleIntegral.rectIntegral g c 2 (-T) T = -((2 : ℂ)*Real.pi*I)*res :=
    split_report_signed_residues ids α lead hc' hT₀ hy₀ hY₀ hh₀ hleft hhoriz hrightP
  have hrerr : ‖∫ t in -T..T, g (eulerPoint t)-f t‖ < 1 := by
    have hp (t : ℝ) : g (eulerPoint t)-f t =
      (phi ids α lead 0 (eulerPoint t)+deriv F (eulerPoint t)/F (eulerPoint t))*K (eulerPoint t) := by
      dsimp only [g,f]
      simp only [div_eq_mul_inv]
      ring
    simp_rw [hp]
    exact report_right_error q J L rightHeight D Y e hy₀ hh₀ hY' hT₀ hTJ hTH hq hq₂ hL hD hhi hc
  have hlead : lead ≠ 0 := by
    intro he
    apply hleft 0
    change (OneSidedSplitPolynomial.splitPolynomial ids α lead).eval ⟨c,0⟩ = 0
    rw [eval_splitPolynomial,he,MulZeroClass.zero_mul]
  have hsep (i : ℕ) (hi : i ∈ ids) : T ≠ (α i).im ∧ -T ≠ (α i).im := by
    exact ⟨sub_ne_zero.1 (abs_pos.1 ((safetyRadius_pos _).trans (hhs i hi).1)),
      sub_ne_zero.1 (abs_pos.1 ((safetyRadius_pos _).trans (hhs i hi).2))⟩
  have hJ' : (1 : ℝ) ≤ jMax := by exact_mod_cast hJ
  have hn : (∫ x : ℝ in (1/4)..2, ‖phi ids α lead 0 ⟨x,T⟩‖)+
      (∫ x : ℝ in (1/4)..2, ‖phi ids α lead 0 ⟨x,-T⟩‖) ≤
        7200*Real.log (1600*(termValue q e : ℝ)*((jMax : ℝ)+8)^2) := hhoriz_cost
  have hnorm := selected_smoothed_average_bound χ hχ ids α lead hlead y (termValue Y e) H
    hy hyY hh' hJ' hT.1 hc'.1 hc₂ hheight hsep hn hrightP hsign hrerr
  exact ⟨a,ha,b,hb,hc',hT,hcut,hleft,hhs,hleft_cost,hnorm⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticTaylorSmoothedBound
