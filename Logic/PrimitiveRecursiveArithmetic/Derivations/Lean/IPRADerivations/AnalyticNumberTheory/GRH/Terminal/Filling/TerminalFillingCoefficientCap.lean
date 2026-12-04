import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingIntegralReading

/-!
# A primitive-recursive cap for the original integral coefficient tables

Each decoded component is at most its parent code. For a Gaussian
rational code, the absolute value of its real numerator is consequently
at most the code, and the real denominator is at least one. Integer cell
readback gives the same bound on the absolute value of each signed
coefficient. One plus the sum of the two table codes is a positive common
cap for the original increasing and marked coefficient matrices.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingCoefficientCap

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf numeratorOf)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardArithmetic (holds_le eval_succ eval_add)
open StandardGaussian (readGaussian readRational readInteger)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix diagram_labels_in first_projection_le
  second_projection_le entry_le_code)
open TerminalFillingDeterminantReading (fillingLabelsIn)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials increasingFillings)
open TerminalFillingIntegralReading (coefficientIntegers read_coefficient_integer)
open TerminalFillingPolynomialRows (coefficientTable subst_coefficientTable commonHorizon subst_commonHorizon)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)

set_option autoImplicit false

variable {k : ℕ}

private theorem term_le (s t : PTm k) (e : Fin k → ℕ)
    (h : ([] : List (Fm PTm k)) ⊢[PRAAx] le s t) : termValue s e ≤ termValue t e :=
  (holds_le s t e).1 (naturalTerms_sound h e (by simp))

/-- The real part decoded from any Gaussian scalar code is bounded by the code. -/
theorem read_real_abs_le_code (q : PTm k) (e : Fin k → ℕ) :
    |(readGaussian q e).re| ≤ (termValue q e : ℝ) := by
  let C := fstT (fstT q)
  let a := (termValue (fstT C) e : ℝ)
  let b := (termValue (sndT C) e : ℝ)
  let V := (termValue q e : ℝ)
  let D := (termValue (denominatorOf (fstT q)) e : ℝ)
  have a_le : a ≤ V := by
    change (termValue (fstT C) e : ℝ) ≤ (termValue q e : ℝ)
    exact_mod_cast term_le _ _ e (le_trans (first_projection_le C)
      (le_trans (first_projection_le (fstT q)) (first_projection_le q)))
  have b_le : b ≤ V := by
    change (termValue (sndT C) e : ℝ) ≤ (termValue q e : ℝ)
    exact_mod_cast term_le _ _ e (le_trans (second_projection_le C)
      (le_trans (first_projection_le (fstT q)) (first_projection_le q)))
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hD : 1 ≤ D := by
    dsimp only [D,denominatorOf]
    rw [eval_succ]
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le (termValue (sndT (fstT q)) e)))
  have hnum : |a - b| ≤ V := by
    rw [abs_le]
    constructor <;> linarith
  change |(a - b) / D| ≤ V
  rw [abs_div,abs_of_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans hD)]
  exact (div_le_self (abs_nonneg _) hD).trans hnum

/-- A coded scalar that reads as a signed integer bounds its natural absolute value. -/
theorem natAbs_le_scalar_code (q : PTm k) (e : Fin k → ℕ) (z : ℤ)
    (h : readGaussian q e = (z : ℂ)) : z.natAbs ≤ termValue q e := by
  have real := congrArg Complex.re h
  rw [Complex.intCast_re] at real
  have abs := read_real_abs_le_code q e
  rw [real, ← Int.cast_abs, ← Int.natCast_natAbs] at abs
  exact_mod_cast abs

/-- Any integer read from a literal matrix cell is bounded by the whole matrix code. -/
theorem natAbs_le_cell_table_code (A i j : PTm k) (e : Fin k → ℕ) (z : ℤ)
    (h : readGaussian (cell A i j) e = (z : ℂ)) : z.natAbs ≤ termValue A e :=
  (natAbs_le_scalar_code _ e z h).trans (term_le (cell A i j) A e
    (le_trans (entry_le_code (entry A i) j) (entry_le_code A i)))

/-- A common positive cap for two coefficient tables at their exact shared horizon. -/
def coefficientCap (F B b d r s : PTm k) : PTm k :=
  let H := commonHorizon F B b d r s
  succ (coefficientTable F b d r H + coefficientTable B b d s H)

ipra_subst coefficientCap [subst_commonHorizon,subst_coefficientTable,ConciseIPRA.PTm.subst_succ]

/-- The two tables' integer coefficient magnitudes are bounded by a single primitive-recursive term. -/
theorem common_coefficient_cap (F B b d r s : PTm k) (e : Fin k → ℕ) {L : ℕ}
    (labelsF : ∀ i : Fin (termValue r e), fillingLabelsIn (entry F (num i.val)) d e L)
    (labelsB : ∀ i : Fin (termValue s e), fillingLabelsIn (entry B (num i.val)) d e L) :
    let H := commonHorizon F B b d r s
    let C := termValue (coefficientCap F B b d r s) e
    1 ≤ C ∧
      (∀ i j, (coefficientIntegers F b d r H e labelsF i j).natAbs ≤ C) ∧
      (∀ i j, (coefficientIntegers B b d s H e labelsB i j).natAbs ≤ C) := by
  dsimp only
  let H := commonHorizon F B b d r s
  let M := coefficientTable F b d r H
  let W := coefficientTable B b d s H
  have width : termValue (coefficientCap F B b d r s) e = termValue M e + termValue W e + 1 := by
    rw [coefficientCap,eval_succ,eval_add]
  refine ⟨by rw [width]; omega, ?_, ?_⟩
  · intro i j
    have h := natAbs_le_cell_table_code M (num i.val) (num j.val) e _
      (read_coefficient_integer F b d r H e labelsF i j)
    rw [width]
    exact h.trans (by omega)
  · intro i j
    have h := natAbs_le_cell_table_code W (num i.val) (num j.val) e _
      (read_coefficient_integer B b d s H e labelsB i j)
    rw [width]
    exact h.trans (by omega)

/-- A term cap derived from the original diagram and marking alone. -/
def diagramCoefficientCap (D P d count : PTm k) : PTm k :=
  coefficientCap (increasingPolynomials D d) (diagramPolynomials D P d count) (diagramRadix D d) d
    (retainedFillingCount D d) count

ipra_subst diagramCoefficientCap [subst_coefficientCap,subst_increasingPolynomials,subst_diagramPolynomials,
  subst_diagramRadix,subst_retainedFillingCount]

/-- The actual increasing and marked integer coefficient matrices share this positive entry cap. -/
theorem diagram_coefficient_cap (D P d count : PTm k) (e : Fin k → ℕ) :
    let F := increasingPolynomials D d
    let B := diagramPolynomials D P d count
    let b := diagramRadix D d
    let r := retainedFillingCount D d
    let H := commonHorizon F B b d r count
    let C := termValue (diagramCoefficientCap D P d count) e
    1 ≤ C ∧
      (∀ i j, (coefficientIntegers F b d r H e (diagram_labels_in D (increasingFillings D d) d r e) i j).natAbs ≤ C) ∧
      (∀ i j, (coefficientIntegers B b d count H e (diagram_labels_in D P d count e) i j).natAbs ≤ C) :=
  common_coefficient_cap _ _ _ _ _ _ e _ _

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingCoefficientCap
