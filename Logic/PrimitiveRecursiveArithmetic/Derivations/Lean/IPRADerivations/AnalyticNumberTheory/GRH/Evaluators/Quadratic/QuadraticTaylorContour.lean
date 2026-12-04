import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticTaylorRightContour
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorContour

/-!
# The original selected contour for the actual quadratic split

Combine the left and horizontal mesh selections with the certified
quadratic right box on the same returned split polynomial.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticTaylorContour

open_ipra
open Set
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open QuadraticTaylorSplit (reportRoots leading reportPolynomial)
open QuadraticTaylorDiskError (select_report_lines)
open QuadraticTaylorRightContour (precision read_precision certified_log_derivative returned_root_real_lt)
open QuadraticCharacterReading (character)
open QuadraticRightBoxGrid (GridCertified)
open QuarticTaylorContour (bins bottom weight cutoff_lt_two)
open OneSidedLeftMesh (abscissa meshDivisions safetyRadius safetyRadius_pos)
open OneSidedHorizontalMesh (height horizontalDivisions)
open OneSidedLocalMajorant (phi)
open OneSidedSplitPolynomial (eval_splitPolynomial)
open scoped Interval BigOperators

variable {n : ℕ}

/-- Select the complete original rectangle from one certified box and
one literal split, with the original weighted left and horizontal bounds. -/
theorem report_contour (q J L rightHeight D s : PTm n) (e : Fin n → ℕ) (H Y : ℕ)
    (hq : Nat.Prime (termValue q e)) (hq₂ : termValue q e ≠ 2) (hL : 0 < termValue L e)
    (hD : 0 < termValue D e) (hJ : 1 ≤ termValue J e)
    (hlo : termValue J e+1 ≤ termValue rightHeight e)
    (hhi : termValue rightHeight e ≤ termValue J e+8)
    (hc : GridCertified (termValue q e) (termValue J e) (termValue L e) (termValue rightHeight e)
      (termValue D e)) :
    letI : NeZero (termValue q e) := ⟨hq.ne_zero⟩
    let k := precision q J D s
    let R := reportRoots q J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e
    let leadingValue := readGaussian (leading q J k) e
    let P := reportPolynomial q J k e
    let F := (character (termValue q e) hq).LFunction
    let modulus := termValue q e
    let jMax := termValue J e
    let d := fun j : ℕ => Real.log (1600*(modulus : ℝ)*(j+8)^2)
    let N := meshDivisions ids.card jMax Y
    let M := horizontalDivisions ids.card
    ∃ a ≤ N, ∃ b ≤ M,
      let c := abscissa N a
      let T := height jMax M b
      c ∈ Icc (1/4) (3/8) ∧ T ∈ Icc (jMax : ℝ) (jMax+1) ∧
      (∀ i ∈ ids, safetyRadius ids.card < |c-(α i).re|) ∧
      (∀ i ∈ ids, safetyRadius ids.card < |T-(α i).im| ∧
        safetyRadius ids.card < |-T-(α i).im|) ∧
      (∀ t : ℝ, P.eval ⟨c,t⟩ ≠ 0) ∧
      (∀ x : ℝ, P.eval ⟨x,T⟩ ≠ 0 ∧ P.eval ⟨x,-T⟩ ≠ 0) ∧
      (∀ t : ℝ, |t| ≤ T → 1/(4*(termValue D e : ℝ)) ≤ ‖P.eval ⟨2,t⟩‖ ∧
        ‖P.derivative.eval ⟨2,t⟩/P.eval ⟨2,t⟩-deriv F ⟨2,t⟩/F ⟨2,t⟩‖ ≤
          (1/2 : ℝ)^(termValue s e)) ∧
      (∀ i ∈ ids, c ≤ (α i).re → (α i).re ≤ 2 → |(α i).im| ≤ T →
        (α i).re < ComplexQuarticBoxCover.left (termValue L e)) ∧
      (∑ v ∈ bins jMax, weight H v.1*(∫ t in bottom v..(bottom v+1),
        ‖phi ids α leadingValue 0 ⟨c,t⟩‖)) ≤
          2800*(∑ v ∈ bins jMax, weight H v.1*d v.1) ∧
      (∫ x in (1/4)..2, ‖phi ids α leadingValue 0 ⟨x,T⟩‖)+
        (∫ x in (1/4)..2, ‖phi ids α leadingValue 0 ⟨x,-T⟩‖) ≤ 7200*d jMax := by
  letI : NeZero (termValue q e) := ⟨hq.ne_zero⟩
  let k := precision q J D s
  let R := reportRoots q J k
  let ids := Finset.range (termValue (length R) e)
  let α := fun i => readGaussian (entry R (num i)) e
  let leadingValue := readGaussian (leading q J k) e
  let P := reportPolynomial q J k e
  let modulus := termValue q e
  let jMax := termValue J e
  let N := meshDivisions ids.card jMax Y
  let M := horizontalDivisions ids.card
  have hk : 3 ≤ termValue k e := by
    rw [show termValue k e = _ from read_precision q J D s e,
      QuarticSplitLogDerivative.comparisonPrecision]
    omega
  obtain ⟨a,ha,b,hb,hcleft,hT,hleft,hhoriz,hleft_cost,hhoriz_cost⟩ :=
    select_report_lines q J k e H Y hq hq₂ hJ hk
  let c := abscissa N a
  let T := height jMax M b
  have hbox₂ : ComplexQuarticBoxCover.InBox (termValue L e) (termValue rightHeight e) 2 := by
    refine ⟨?_,?_,?_⟩
    · exact (cutoff_lt_two _ hL).le
    · norm_num
    · rw [show (2 : ℂ).im = 0 from by norm_num,abs_zero]
      exact Nat.cast_nonneg _
  have hlead : leadingValue ≠ 0 := by
    intro he
    have hz := (certified_log_derivative q J L rightHeight D s e hq hq₂ hL hD hhi hc hbox₂).1
    change 1/(4*(termValue D e : ℝ)) ≤ ‖P.eval 2‖ at hz
    rw [show P = reportPolynomial q J k e from rfl,reportPolynomial,eval_splitPolynomial] at hz
    change 1/(4*(termValue D e : ℝ)) ≤ ‖leadingValue * ∏ i ∈ ids, (2-α i)‖ at hz
    rw [he,MulZeroClass.zero_mul,norm_zero] at hz
    have hpos : (0 : ℝ) < termValue D e := by exact_mod_cast hD
    exact (not_le_of_gt (one_div_pos.2 (mul_pos (by norm_num) hpos))) hz
  have hP (z : ℂ) (hno : ∀ i ∈ ids, z ≠ α i) : P.eval z ≠ 0 := by
    rw [show P = reportPolynomial q J k e from rfl,reportPolynomial,eval_splitPolynomial]
    exact mul_ne_zero hlead (Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 (hno i hi))
  have hleft_ne (t : ℝ) : P.eval ⟨c,t⟩ ≠ 0 := by
    refine hP _ (fun i hi he => ?_)
    have hcoord : c = (α i).re := congrArg Complex.re he
    have hp := (safetyRadius_pos ids.card).trans (hleft i hi)
    change 0 < |c-(α i).re| at hp
    rw [hcoord,_root_.sub_self,abs_zero] at hp
    exact (_root_.lt_irrefl (0 : ℝ)) hp
  have hhoriz_ne (x : ℝ) : P.eval ⟨x,T⟩ ≠ 0 ∧ P.eval ⟨x,-T⟩ ≠ 0 := by
    have aux (t : ℝ) (hsep : ∀ i ∈ ids, safetyRadius ids.card < |t-(α i).im|) :
        P.eval ⟨x,t⟩ ≠ 0 := by
      refine hP _ (fun i hi he => ?_)
      have hcoord : t = (α i).im := congrArg Complex.im he
      have hp := (safetyRadius_pos ids.card).trans (hsep i hi)
      rw [hcoord,_root_.sub_self,abs_zero] at hp
      exact (_root_.lt_irrefl (0 : ℝ)) hp
    exact ⟨aux T (fun i hi => (hhoriz i hi).1), aux (-T) (fun i hi => (hhoriz i hi).2)⟩
  have hheight : T ≤ (termValue rightHeight e : ℝ) := hT.2.trans (by exact_mod_cast hlo)
  refine ⟨a,ha,b,hb,hcleft,hT,hleft,hhoriz,hleft_ne,hhoriz_ne,?_,?_,hleft_cost,hhoriz_cost⟩
  · intro t ht
    have hbox : ComplexQuarticBoxCover.InBox (termValue L e) (termValue rightHeight e) ⟨2,t⟩ :=
      ⟨(cutoff_lt_two _ hL).le,by norm_num,ht.trans hheight⟩
    exact certified_log_derivative q J L rightHeight D s e hq hq₂ hL hD hhi hc hbox
  · intro i hi _ hr ht
    exact returned_root_real_lt q J L rightHeight D s e hq hq₂ hL hD hhi hc i
      (Finset.mem_range.1 hi) (hr.trans (by norm_num)) (ht.trans hheight)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticTaylorContour
