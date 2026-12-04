import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianTaylorRows
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorComputedApproximation
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorScheduledTable

/-!
# The literal descending quadratic table and its centered Horner value
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorScheduledTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open GaussianRationalHorner (evaluate canonical_congr)
open GaussianRationalSyntheticDivision (canonicalCoefficients)
open GaussianGridRootBudget (eval_shifted_eq_eval_centered)
open StandardGaussian (readGaussian readGaussian_congr)
open StandardGaussianFiniteFolds (read_evaluate)
open QuarticTaylorBudgets (termCountFor coefficientPrecisionFor read_termCountFor read_coefficientPrecisionFor)
open QuarticTaylorScheduledTable (twoQuery read_twoQuery)
open PrincipalTaylorCoefficientProgram (scheduledCoefficientF scheduled_coefficient_at scheduled_coefficient_canonical)
open PrincipalTaylorComputedApproximation (computedApproximant computedApproximant_error)
open QuarticTaylorApproximation (anchor innerRadius mem_inner_disk_of_rectangle)
open DirichletCharacter
open PrincipalRegularizedFactors (norm_principal_at_two)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual principal coefficient polynomial, in descending order. -/
def scheduledTable (q J k : PTm n) : PTm n :=
  GaussianTaylorRows.table scheduledCoefficientF (termCountFor q J k) q J (coefficientPrecisionFor q J k)

def scheduledTableF : PR 3 :=
  PTm.toPR (scheduledTable (var 0) (var 1) (var 2) : PTm 3)

ipra_subst scheduledTable [GaussianTaylorRows.subst_table, QuarticTaylorBudgets.subst_termCountFor,
  QuarticTaylorBudgets.subst_coefficientPrecisionFor]

theorem scheduled_table_at (q J k : PTm n) : Γ ⊢[PRAAx]
    ConciseIPRA.PTm.app scheduledTableF ![q,J,k] ≐ scheduledTable q J k := by
  unfold scheduledTableF
  refine (toPR_eq (Γ := Γ) (scheduledTable (var 0) (var 1) (var 2) : PTm 3) ![q,J,k]).eqTrans ?_
  rw [subst_scheduledTable]
  simp only [Syn.subst_var]
  exact .eqRefl _

theorem scheduled_length (q J k : PTm n) : Γ ⊢[PRAAx]
    length (scheduledTable q J k) ≐ termCountFor q J k :=
  GaussianTaylorRows.table_length _ _ _ _ _

theorem scheduled_lookup (q J k i : PTm n) (hi : Γ ⊢[PRAAx] lt i (termCountFor q J k)) :
    Γ ⊢[PRAAx] entry (scheduledTable q J k) i ≐
      PrincipalTaylorCoefficientProgram.scheduledCoefficient q J (coefficientPrecisionFor q J k)
        (monus (termCountFor q J k) (succ i)) :=
  (GaussianTaylorRows.lookup _ _ _ _ _ _ hi).eqTrans (scheduled_coefficient_at _ _ _ _)

theorem scheduled_canonical (q J k : PTm n) : Γ ⊢[PRAAx]
    canonicalCoefficients (scheduledTable q J k) := by
  have hF : GaussianTaylorRows.canonicalEvaluator scheduledCoefficientF := by
    intro d Δ q' J' s' j'
    exact canonical_congr (scheduled_coefficient_at q' J' s' j')
      (scheduled_coefficient_canonical q' J' s' j')
  exact GaussianTaylorRows.table_canonical _ hF _ _ _ _

/-- Centered Horner evaluation reads as the computed polynomial at the
corresponding point in the report's original coordinate. -/
theorem read_scheduled (q J k x : PTm n) (e : Fin n → ℕ) :
    readGaussian (evaluate (scheduledTable q J k) x) e =
      (computedApproximant (termValue q e) (termValue J e) (termValue k e)).eval
        (readGaussian x e+(anchor (termValue J e) : ℂ)) := by
  rw [read_evaluate,scheduledTable,GaussianTaylorRows.bufferPolynomial_eq,
    read_termCountFor,read_coefficientPrecisionFor,computedApproximant]
  rw [eval_shifted_eq_eval_centered _ (anchor (termValue J e) : ℂ),add_sub_cancel_right]
  rfl

theorem read_scheduled_program (q J k x : PTm n) (e : Fin n → ℕ) :
    readGaussian (evaluate (ConciseIPRA.PTm.app scheduledTableF ![q,J,k]) x) e =
      (computedApproximant (termValue q e) (termValue J e) (termValue k e)).eval
        (readGaussian x e+(anchor (termValue J e) : ℂ)) := by
  rw [readGaussian_congr e (GaussianRationalMonicReduction.evaluate_congr
    (scheduled_table_at q J k) (.eqRefl _))]
  exact read_scheduled q J k x e

theorem read_scheduled_error (q J k x : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e)
    (hx : ‖readGaussian x e‖ ≤ innerRadius (termValue J e)) :
    letI : NeZero (termValue q e) := ⟨hq.ne'⟩
    ‖readGaussian (evaluate (ConciseIPRA.PTm.app scheduledTableF ![q,J,k]) x) e -
      LFunctionTrivChar₁ (termValue q e)
        (readGaussian x e+(anchor (termValue J e) : ℂ))‖ ≤ (1/2 : ℝ)^(termValue k e) := by
  letI : NeZero (termValue q e) := ⟨hq.ne'⟩
  rw [read_scheduled_program]
  exact computedApproximant_error _ _ _ (by simpa only [add_sub_cancel_right] using hx)

/-- The real center query provides the nonzero entry point to the degree
scan for the same principal coefficient buffer. -/
theorem read_scheduled_at_two_margin (q J k : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hk : 3 ≤ termValue k e) :
    1/8 ≤ ‖readGaussian (evaluate (scheduledTable q J k) (twoQuery J)) e‖ := by
  letI : NeZero (termValue q e) := ⟨hq.ne'⟩
  have hz : ‖(2 : ℂ)-(anchor (termValue J e) : ℂ)‖ ≤ innerRadius (termValue J e) :=
    mem_inner_disk_of_rectangle _ (by norm_num) (by norm_num) (by simp [abs_zero]; positivity)
  have herr := computedApproximant_error (termValue q e) (termValue J e) (termValue k e) hz
  have h₂ := norm_principal_at_two (termValue q e) (z := 2) (by norm_num)
  have hsmall : (1/2 : ℝ)^(termValue k e) ≤ 1/8 :=
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hk).trans_eq (by norm_num)
  rw [read_scheduled,read_twoQuery,sub_add_cancel]
  have hnorm := norm_sub_norm_le (LFunctionTrivChar₁ (termValue q e) 2)
    ((computedApproximant (termValue q e) (termValue J e) (termValue k e)).eval 2)
  rw [norm_sub_rev] at hnorm
  linarith only [herr.trans hsmall,h₂,hnorm]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorScheduledTable
