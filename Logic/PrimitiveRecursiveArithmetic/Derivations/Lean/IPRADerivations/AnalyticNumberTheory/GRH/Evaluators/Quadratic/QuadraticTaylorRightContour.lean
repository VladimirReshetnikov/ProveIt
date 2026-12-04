import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticRightBoxGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticTaylorDiskError
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorRightContour

/-!
# Right-hand comparison for the actual quadratic split

The finite quadratic vertex certificate supplies a uniform margin.
The scheduled split then pays the requested logarithmic-derivative
precision everywhere in that box, and its rational root scan exhausts
the actual returned list.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticTaylorRightContour

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)
open QuarticTaylorBudgets (strictBinaryLength read_strictBinaryLength)
open QuarticSplitLogDerivative (comparisonPrecision comparison_payment
  log_derivative_error_of_nonprincipal_disk_approximation)
open QuadraticRightBoxGrid (GridCertified LFunction_box_margin re_box_lower)
open ComplexQuarticBoxCover (InBox left)
open QuadraticCharacterReading (character character_ne_principal)
open QuadraticTaylorSplit (reportPolynomial reportRoots leading)
open QuadraticTaylorDiskError (reportPolynomial_error)
open QuarticTaylorRightScan (scanF)
open QuarticTaylorRightContour (read_scan_exhausts_of_root_exclusion)
open OneSidedSplitPolynomial (splitPolynomial eval_splitPolynomial)

variable {n : ℕ}

/-- The original comparison budget with the quadratic modulus supplied directly. -/
def precision (q J D s : PTm n) : PTm n :=
  let cap := num 256*q*(one+num 128*(J+num 14))
  let cost := num 1024*D+num 8*pw D two*cap
  s+num 3+strictBinaryLength (num 4*D+cost)

theorem read_precision (q J D s : PTm n) (e : Fin n → ℕ) :
    termValue (precision q J D s) e =
      comparisonPrecision (termValue q e) (termValue J e) (termValue D e) (termValue s e) := by
  unfold precision comparisonPrecision QuarticSplitLogDerivative.comparisonCost QuarticSplitLogDerivative.derivativeCap
  simp only [eval_add,eval_mul,eval_pw,eval_two,eval_numeral,read_strictBinaryLength]
  rfl

/-- The actual translated split has a positive margin and the requested
logarithmic-derivative tolerance throughout the certified box. -/
theorem certified_log_derivative (q J L H D s : PTm n) (e : Fin n → ℕ)
    (hq : Nat.Prime (termValue q e)) (hq₂ : termValue q e ≠ 2)
    (hL : 0 < termValue L e) (hD : 0 < termValue D e) (hHJ : termValue H e ≤ termValue J e+8)
    (hc : GridCertified (termValue q e) (termValue J e) (termValue L e) (termValue H e) (termValue D e))
    {z : ℂ} (hz : InBox (termValue L e) (termValue H e) z) :
    letI : NeZero (termValue q e) := ⟨hq.ne_zero⟩
    let P := reportPolynomial q J (precision q J D s) e
    let F := (character (termValue q e) hq).LFunction
    1/(4*(termValue D e : ℝ)) ≤ ‖P.eval z‖ ∧
      ‖P.derivative.eval z/P.eval z-deriv F z/F z‖ ≤ (1/2 : ℝ)^(termValue s e) := by
  letI : NeZero (termValue q e) := ⟨hq.ne_zero⟩
  let K := precision q J D s
  let p := termValue K e
  let ε := (1/2 : ℝ)^p
  let P := reportPolynomial q J K e
  let χ := character (termValue q e) hq
  let μ : ℝ := 1/(2*(termValue D e : ℝ))
  have hD₀ : 0 < (termValue D e : ℝ) := by exact_mod_cast hD
  have hμ : 0 < μ := by unfold μ; positivity
  have hhalf : μ/2 = 1/(4*(termValue D e : ℝ)) := by unfold μ; ring
  have hp : p = comparisonPrecision (termValue q e) (termValue J e) (termValue D e) (termValue s e) :=
    read_precision q J D s e
  have h₂ : 2 ≤ p := by rw [hp,comparisonPrecision]; omega
  have hpay := comparison_payment (termValue q e) (termValue J e) (termValue D e) (termValue s e) hD
  have hpay₁ : ε ≤ μ/2 := by dsimp only [ε]; rw [hp,hhalf]; exact hpay.1
  have hpay₂ : (QuarticSplitLogDerivative.comparisonCost (termValue q e) (termValue J e)
      (termValue D e) : ℝ)*ε ≤ (1/2 : ℝ)^(termValue s e) := by
    dsimp only [ε]
    rw [hp]
    exact hpay.2
  have hheight : |z.im| ≤ (termValue J e : ℝ)+8 := hz.2.2.trans (by exact_mod_cast hHJ)
  have hlo : μ ≤ ‖χ.LFunction z‖ :=
    LFunction_box_margin (termValue q e) (termValue J e) (termValue L e)
      (termValue H e) (termValue D e) hq hq₂ hL hD hHJ hc hz
  obtain ⟨hP,hcomp⟩ := log_derivative_error_of_nonprincipal_disk_approximation χ
    (character_ne_principal (termValue q e) hq hq₂) (termValue J e) P hμ hpay₁
    (fun _ hw => reportPolynomial_error q J K e hq hq₂ h₂ hw) (re_box_lower hz) hz.2.1 hheight hlo
  rw [hhalf] at hP
  have hcost : 512*ε/μ+2*(QuarticSplitLogDerivative.derivativeCap (termValue q e)
      (termValue J e) : ℝ)*ε/μ^2 =
      (QuarticSplitLogDerivative.comparisonCost (termValue q e) (termValue J e) (termValue D e) : ℝ)*ε := by
    unfold μ QuarticSplitLogDerivative.comparisonCost
    push_cast
    field_simp
    ring
  exact ⟨hP,hcomp.trans (hcost.le.trans hpay₂)⟩

/-- Every actual returned root lies outside the closed tested box. -/
theorem returned_root_outside (q J L H D s : PTm n) (e : Fin n → ℕ)
    (hq : Nat.Prime (termValue q e)) (hq₂ : termValue q e ≠ 2)
    (hL : 0 < termValue L e) (hD : 0 < termValue D e) (hHJ : termValue H e ≤ termValue J e+8)
    (hc : GridCertified (termValue q e) (termValue J e) (termValue L e) (termValue H e) (termValue D e))
    (i : ℕ) (hi : i < termValue (length (reportRoots q J (precision q J D s))) e) :
    ¬ InBox (termValue L e) (termValue H e)
      (readGaussian (entry (reportRoots q J (precision q J D s)) (num i)) e) := by
  let K := precision q J D s
  let R := reportRoots q J K
  let α := fun j => readGaussian (entry R (num j)) e
  intro hbox
  have hlo := (certified_log_derivative q J L H D s e hq hq₂ hL hD hHJ hc hbox).1
  have he : (reportPolynomial q J K e).eval (α i) = 0 := by
    rw [reportPolynomial,eval_splitPolynomial]
    have hp : (∏ j ∈ Finset.range (termValue (length R) e), (α i-α j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.2 hi) (_root_.sub_self _)
    change readGaussian (leading q J K) e *
      (∏ j ∈ Finset.range (termValue (length R) e), (α i-α j)) = 0
    rw [hp,MulZeroClass.mul_zero]
  change 1/(4*(termValue D e : ℝ)) ≤ ‖(reportPolynomial q J K e).eval (α i)‖ at hlo
  rw [he,norm_zero] at hlo
  have hpos : (0 : ℝ) < termValue D e := by exact_mod_cast hD
  exact (not_le_of_gt (one_div_pos.2 (mul_pos (by norm_num) hpos))) hlo

/-- The same literal bounded scan as in the quartic case exhausts the quadratic list. -/
theorem read_scan_exhausts (q J L H D s : PTm n) (e : Fin n → ℕ)
    (hq : Nat.Prime (termValue q e)) (hq₂ : termValue q e ≠ 2)
    (hL : 0 < termValue L e) (hD : 0 < termValue D e) (hHJ : termValue H e ≤ termValue J e+8)
    (hc : GridCertified (termValue q e) (termValue J e) (termValue L e) (termValue H e) (termValue D e)) :
    let R := reportRoots q J (precision q J D s)
    termValue (ap3 scanF R L H) e = termValue (length R) e :=
  read_scan_exhausts_of_root_exclusion _ L H e hL
    (returned_root_outside q J L H D s e hq hq₂ hL hD hHJ hc)

/-- Any returned root in the contour's vertical range is strictly left of
the analytic cutoff if it lies to the left of the rightmost box edge. -/
theorem returned_root_real_lt (q J L H D s : PTm n) (e : Fin n → ℕ)
    (hq : Nat.Prime (termValue q e)) (hq₂ : termValue q e ≠ 2)
    (hL : 0 < termValue L e) (hD : 0 < termValue D e) (hHJ : termValue H e ≤ termValue J e+8)
    (hc : GridCertified (termValue q e) (termValue J e) (termValue L e) (termValue H e) (termValue D e))
    (i : ℕ) (hi : i < termValue (length (reportRoots q J (precision q J D s))) e) :
    let z := readGaussian (entry (reportRoots q J (precision q J D s)) (num i)) e
    z.re ≤ 4 → |z.im| ≤ (termValue H e : ℝ) → z.re < left (termValue L e) := by
  intro z hre him
  exact _root_.lt_of_not_ge fun h =>
    returned_root_outside q J L H D s e hq hq₂ hL hD hHJ hc i hi ⟨h,hre,him⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticTaylorRightContour
