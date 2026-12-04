import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorRightScan
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticSplitLogDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorDiskError

/-!
# The certified right box for the actual quartic split

A certified grid and its numerical margin exclude every returned root
from the right box. The bounded rational scan therefore exhausts the
actual translated list. The exclusion and log-derivative estimate are
stated in the standard interpretation of the object program.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorRightContour

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic
open RationalArgmin (rationalLE)
open StandardGaussian (readRational readGaussian readInteger readInteger_nat read_represented read_represented_model)
open StandardGaussianFiniteFolds (eval_numeral read_inst2_congr)
open StandardGaussianCoefficientError (read_rationalLE)
open QuarticTaylorRightScan
open QuarticTaylorDiskProgram (reportRoots leading)
open QuarticTaylorReturnedFactors (reportPolynomial)
open QuarticTaylorDiskError (reportPolynomial_error)
open QuarticCharacterReading (character)
open ComplexQuarticBoxCover (GridCertified)
open OneSidedSplitPolynomial (splitPolynomial eval_splitPolynomial)
open scoped Fm BigOperators

variable {n : ℕ}

theorem read_precision (m J D s : PTm n) (e : Fin n → ℕ) :
    termValue (precision m J D s) e =
      QuarticSplitLogDerivative.comparisonPrecision (4*termValue m e+1) (termValue J e)
        (termValue D e) (termValue s e) := by
  unfold precision QuarticSplitLogDerivative.comparisonPrecision
  rw [eval_add,eval_add,eval_numeral,QuarticTaylorBudgets.read_strictBinaryLength,
    eval_add,eval_mul,eval_numeral]
  unfold comparisonCost QuarticSplitLogDerivative.comparisonCost derivativeCap
    QuarticSplitLogDerivative.derivativeCap
  simp only [eval_mul,eval_add,eval_pw,eval_two,eval_numeral,QuarticCharacterReading.eval_qchP]
  rfl

private theorem read_leftEdge (L : PTm n) (e : Fin n → ℕ) (hL : 0 < termValue L e) :
    readRational (leftEdge L) e = ComplexQuarticBoxCover.left (termValue L e) := by
  let d := num 16*L
  let a := ZT.ofNat (num 8*L+one)
  have hd : 0 < termValue d e := by
    dsimp only [d]
    rw [eval_mul,eval_numeral]
    exact Nat.mul_pos (by decide) hL
  have h := RationalIntegerNormalization.normalize_preserves_value
    (Γ := [le one d]) a d Prf.hyp0
  have hh : naturalTerms.Holds (le one d) e := (holds_le _ _ e).2 (by
    change 1 ≤ termValue d e
    omega)
  rw [leftEdge,read_represented_model _ _ _ e (naturalTerms_sound h e (by simpa using hh)) hd,
    readInteger_nat,eval_add,eval_mul,eval_numeral]
  have h₁ : termValue (one : PTm n) e = 1 := rfl
  rw [h₁,eval_mul,eval_numeral,ComplexQuarticBoxCover.left]
  push_cast
  have hh' : (termValue L e : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp
  ring

private theorem read_rightEdge (e : Fin n → ℕ) :
    readRational (rightEdge : PTm n) e = 4 := by
  have h : 0 < termValue (one : PTm n) e := by change 0 < 1; decide
  rw [rightEdge,read_represented _ _ _ e
    (RationalIntegerNormalization.normalize_preserves_value _ _ (le_refl one)) h,
    readInteger_nat,eval_numeral]
  have h₁ : termValue (one : PTm n) e = 1 := rfl
  rw [h₁, Nat.cast_one, _root_.div_one]
  norm_num

private theorem read_topEdge (H : PTm n) (e : Fin n → ℕ) :
    readRational (topEdge H) e = (termValue H e : ℝ) := by
  have h : 0 < termValue (one : PTm n) e := by change 0 < 1; decide
  rw [topEdge,read_represented _ _ _ e
    (RationalIntegerNormalization.normalize_preserves_value _ _ (le_refl one)) h,
    readInteger_nat]
  have h₁ : termValue (one : PTm n) e = 1 := rfl
  rw [h₁, Nat.cast_one, _root_.div_one]

private theorem read_bottomEdge (H : PTm n) (e : Fin n → ℕ) :
    readRational (bottomEdge H) e = -(termValue H e : ℝ) := by
  have h : 0 < termValue (one : PTm n) e := by change 0 < 1; decide
  rw [bottomEdge,read_represented _ _ _ e
    (RationalIntegerNormalization.normalize_preserves_value _ _ (le_refl one)) h]
  have h₁ : termValue (one : PTm n) e = 1 := rfl
  simp only [readInteger, eval_zero, Nat.cast_zero, _root_.zero_sub, h₁, Nat.cast_one, _root_.div_one]

/-- A successful rational membership test reads into the original closed right box. -/
theorem read_inBox (L H z : PTm n) (e : Fin n → ℕ) (hL : 0 < termValue L e)
    (h : naturalTerms.Holds (inBox L H z) e) :
    ComplexQuarticBoxCover.InBox (termValue L e) (termValue H e) (readGaussian z e) := by
  change (naturalTerms.Holds (rationalLE (leftEdge L) (fstT z)) e ∧
      naturalTerms.Holds (rationalLE (fstT z) rightEdge) e) ∧
    naturalTerms.Holds (rationalLE (bottomEdge H) (sndT z)) e ∧
      naturalTerms.Holds (rationalLE (sndT z) (topEdge H)) e at h
  have h₁ := read_rationalLE _ _ e h.1.1
  have h₂ := read_rationalLE _ _ e h.1.2
  have h₃ := read_rationalLE _ _ e h.2.1
  have h₄ := read_rationalLE _ _ e h.2.2
  rw [read_leftEdge L e hL] at h₁
  rw [read_rightEdge] at h₂
  rw [read_bottomEdge] at h₃
  rw [read_topEdge] at h₄
  exact ⟨h₁,h₂,abs_le.2 ⟨h₃,h₄⟩⟩

/-- The actual output polynomial inherits the positive box margin and
the requested logarithmic-derivative tolerance. -/
theorem certified_log_derivative (m J L H D s : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1)) (hL : 0 < termValue L e)
    (hD : 0 < termValue D e) (hHJ : termValue H e ≤ termValue J e+8)
    {stages radii}
    (hc : GridCertified (termValue m e) (termValue L e) (termValue H e) (termValue D e) stages radii)
    {z : ℂ} (hz : ComplexQuarticBoxCover.InBox (termValue L e) (termValue H e) z) :
    let P := reportPolynomial m J (precision m J D s) e
    let F := (character (termValue m e) hm).LFunction
    1/(4*(termValue D e : ℝ)) ≤ ‖P.eval z‖ ∧
      ‖P.derivative.eval z/P.eval z-deriv F z/F z‖ ≤ (1/2 : ℝ)^(termValue s e) := by
  let K := precision m J D s
  let q := 4*termValue m e+1
  let p := termValue K e
  let ε := (1/2 : ℝ)^p
  let P := reportPolynomial m J K e
  have hp : p = QuarticSplitLogDerivative.comparisonPrecision q (termValue J e)
      (termValue D e) (termValue s e) := read_precision m J D s e
  have h₃ : 3 ≤ p := by
    rw [hp,QuarticSplitLogDerivative.comparisonPrecision]
    omega
  have hpay := QuarticSplitLogDerivative.comparison_payment q (termValue J e)
    (termValue D e) (termValue s e) hD
  have hpay₁ : ε ≤ 1/(4*(termValue D e : ℝ)) := by
    dsimp only [ε]
    rw [hp]
    exact hpay.1
  have hpay₂ : (QuarticSplitLogDerivative.comparisonCost q (termValue J e) (termValue D e) : ℝ)*ε ≤
      (1/2 : ℝ)^(termValue s e) := by
    dsimp only [ε]
    rw [hp]
    exact hpay.2
  have hb := QuarticSplitLogDerivative.log_derivative_error_of_certified_box
    (termValue m e) (termValue J e) (termValue L e) (termValue H e) (termValue D e)
    hm hL hD hHJ hc P hpay₁ (fun _ hw => reportPolynomial_error m J K e hm (by omega) hw) hz
  refine ⟨hb.1,hb.2.trans ?_⟩
  unfold QuarticSplitLogDerivative.comparisonCost at hpay₂
  push_cast [q] at hpay₂
  exact hpay₂

/-- No root of the actual translated list can be in the certified box. -/
theorem returned_root_outside (m J L H D s : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1)) (hL : 0 < termValue L e)
    (hD : 0 < termValue D e) (hHJ : termValue H e ≤ termValue J e+8)
    {stages radii}
    (hc : GridCertified (termValue m e) (termValue L e) (termValue H e) (termValue D e) stages radii)
    (i : ℕ) (hi : i < termValue (length (reportRoots m J (precision m J D s))) e) :
    ¬ ComplexQuarticBoxCover.InBox (termValue L e) (termValue H e)
      (readGaussian (entry (reportRoots m J (precision m J D s)) (num i)) e) := by
  let K := precision m J D s
  let R := reportRoots m J K
  let α := fun j => readGaussian (entry R (num j)) e
  intro hbox
  have hlo := (certified_log_derivative m J L H D s e hm hL hD hHJ hc hbox).1
  have he : (reportPolynomial m J K e).eval (α i) = 0 := by
    rw [reportPolynomial,eval_splitPolynomial]
    have hp : (∏ j ∈ Finset.range (termValue (length R) e), (α i-α j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.2 hi) (_root_.sub_self _)
    change readGaussian (leading m J K) e *
      (∏ j ∈ Finset.range (termValue (length R) e), (α i-α j)) = 0
    rw [hp, MulZeroClass.mul_zero]
  change 1/(4*(termValue D e : ℝ)) ≤ ‖(reportPolynomial m J K e).eval (α i)‖ at hlo
  rw [he,norm_zero] at hlo
  have hpos : (0 : ℝ) < termValue D e := by exact_mod_cast hD
  exact (not_le_of_gt (one_div_pos.2 (mul_pos (by norm_num) hpos))) hlo

theorem read_scan_exhausts_of_root_exclusion (R L H : PTm n) (e : Fin n → ℕ)
    (hL : 0 < termValue L e)
    (hout : ∀ i < termValue (length R) e, ¬ ComplexQuarticBoxCover.InBox (termValue L e)
      (termValue H e) (readGaussian (entry R (num i)) e)) :
    termValue (ap3 scanF R L H) e = termValue (length R) e := by
  let a := scan R L H
  let i := termValue a e
  rw [StandardArithmetic.eval_eq e (scan_at R L H)]
  have hb := (holds_le _ _ e).1 (naturalTerms_sound (scan_bound (Γ := []) R L H) e (by simp))
  rcases _root_.lt_or_eq_of_le hb with hi | he
  · have guard : naturalTerms.Holds (lt a (length R)) e := (holds_lt _ _ e).2 hi
    have hbox := read_inBox L H (entry R a) e hL
      (naturalTerms_sound (scan_hit R L H (Γ := [lt a (length R)]) Prf.hyp0) e (by simpa using guard))
    have hidx : termValue a e = termValue (num i) e := (eval_numeral i e).symm
    have hentry : readGaussian (entry R a) e = readGaussian (entry R (num i)) e := by
      simpa only [inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
        read_inst2_congr (entry (var 0 : PTm 2) (var 1)) e rfl hidx
    rw [hentry] at hbox
    exact False.elim (hout i hi hbox)
  · exact he

/-- The literal bounded rational scan exhausts the returned list.
Its success specification is an object derivation. The exhaustion here
uses the standard-model interpretation of the original certified box. -/
theorem read_scan_exhausts (m J L H D s : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1)) (hL : 0 < termValue L e)
    (hD : 0 < termValue D e) (hHJ : termValue H e ≤ termValue J e+8)
    {stages radii}
    (hc : GridCertified (termValue m e) (termValue L e) (termValue H e) (termValue D e) stages radii) :
    let R := reportRoots m J (precision m J D s)
    termValue (ap3 scanF R L H) e = termValue (length R) e :=
  read_scan_exhausts_of_root_exclusion _ L H e hL
    (returned_root_outside m J L H D s e hm hL hD hHJ hc)

/-- Every returned root crossing an original contour of height at most H
lies strictly left of the certified right-side cutoff. -/
theorem returned_root_real_lt (m J L H D s : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1)) (hL : 0 < termValue L e)
    (hD : 0 < termValue D e) (hHJ : termValue H e ≤ termValue J e+8)
    {stages radii}
    (hc : GridCertified (termValue m e) (termValue L e) (termValue H e) (termValue D e) stages radii)
    (i : ℕ) (hi : i < termValue (length (reportRoots m J (precision m J D s))) e) :
    let z := readGaussian (entry (reportRoots m J (precision m J D s)) (num i)) e
    z.re ≤ 4 → |z.im| ≤ (termValue H e : ℝ) →
      z.re < ComplexQuarticBoxCover.left (termValue L e) := by
  intro z hre him
  exact _root_.lt_of_not_ge fun h =>
    returned_root_outside m J L H D s e hm hL hD hHJ hc i hi ⟨h,hre,him⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorRightContour
