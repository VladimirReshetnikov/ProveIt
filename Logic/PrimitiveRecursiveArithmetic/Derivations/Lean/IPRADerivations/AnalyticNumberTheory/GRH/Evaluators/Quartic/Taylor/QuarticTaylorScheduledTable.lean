import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorTableReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorBudgets
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicReduction

/-!
# The finite Taylor table with both budgets computed internally

The three-input code computes the degree and common requested precision,
then installs the literal scheduled coefficients in descending order.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorScheduledTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open GaussianRationalHorner (evaluate ofGaussian)
open GaussianRationalSyntheticDivision (canonicalCoefficients)
open QuarticTaylorBudgets (termCount coefficientPrecision read_termCount read_coefficientPrecision)
open QuarticTaylorCoefficientTable (tableF table_at table_length table_canonical lookup_degree)
open QuarticTaylorCoefficientProgram (scheduledCoefficient)
open QuarticTaylorTableReading (read_computed_approximant)
open QuarticTaylorComputedApproximation (computedApproximant computedApproximant_error)
open QuarticCharacterReading (character)
open StandardGaussian (readGaussian readGaussian_congr read_ofGaussian readInteger readInteger_nat)
open StandardArithmetic (eval_zero)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scheduledTable (m J k : PTm n) : PTm n :=
  ConciseIPRA.PTm.app tableF ![termCount m J k,m,J,coefficientPrecision m J k]

def scheduledTableF : PR 3 :=
  PTm.toPR (scheduledTable (var 0) (var 1) (var 2) : PTm 3)

@[simp] theorem subst_scheduledTable {r : ℕ} (σ : Fin n → PTm r) (m J k : PTm n) :
    Syn.subst σ (scheduledTable m J k) =
      scheduledTable (Syn.subst σ m) (Syn.subst σ J) (Syn.subst σ k) := by
  unfold scheduledTable
  simp only [ConciseIPRA.PTm.subst_app]
  congr 1
  funext j
  fin_cases j
  · change Syn.subst σ (termCount m J k) = _
    simp
  · rfl
  · rfl
  · change Syn.subst σ (coefficientPrecision m J k) = _
    simp

theorem scheduled_table_at (m J k : PTm n) : Γ ⊢[PRAAx]
    ConciseIPRA.PTm.app scheduledTableF ![m,J,k] ≐ scheduledTable m J k := by
  unfold scheduledTableF
  refine (toPR_eq (Γ := Γ) (scheduledTable (var 0) (var 1) (var 2) : PTm 3) ![m,J,k]).eqTrans ?_
  rw [subst_scheduledTable]
  simp only [Syn.subst_var]
  exact .eqRefl _

theorem scheduled_length (m J k : PTm n) : Γ ⊢[PRAAx]
    length (scheduledTable m J k) ≐ termCount m J k :=
  (congrFst (table_at (termCount m J k) m J (coefficientPrecision m J k))).eqTrans
    (table_length (termCount m J k) m J (coefficientPrecision m J k))

theorem scheduled_lookup_degree (m J k j : PTm n) (hj : Γ ⊢[PRAAx] lt j (termCount m J k)) :
    Γ ⊢[PRAAx] entry (scheduledTable m J k) (monus (termCount m J k) (succ j)) ≐
      scheduledCoefficient m J (coefficientPrecision m J k) j :=
  (entry_congr (table_at (termCount m J k) m J (coefficientPrecision m J k)) (.eqRefl _)).eqTrans
    (lookup_degree (termCount m J k) m J (coefficientPrecision m J k) j hj)

theorem scheduled_canonical (m J k : PTm n) : Γ ⊢[PRAAx]
    canonicalCoefficients (scheduledTable m J k) :=
  GaussianRationalMonicReduction.canonical_coefficients_congr
    (table_at (termCount m J k) m J (coefficientPrecision m J k))
    (table_canonical (termCount m J k) m J (coefficientPrecision m J k))

/-- Horner evaluation of the fully scheduled coefficient table. -/
theorem read_scheduled (m J k x : PTm n) (e : Fin n → ℕ) :
    readGaussian (evaluate (scheduledTable m J k) x) e =
      (computedApproximant (termValue m e) (termValue J e) (termValue k e)).eval
        (readGaussian x e+(QuarticTaylorApproximation.anchor (termValue J e) : ℂ)) :=
  read_computed_approximant (termCount m J k) m J (coefficientPrecision m J k) k x e
    (read_termCount m J k e) (read_coefficientPrecision m J k e)

/-- The same statement for the literal PR3 application. -/
theorem read_scheduled_program (m J k x : PTm n) (e : Fin n → ℕ) :
    readGaussian (evaluate (ConciseIPRA.PTm.app scheduledTableF ![m,J,k]) x) e =
      (computedApproximant (termValue m e) (termValue J e) (termValue k e)).eval
        (readGaussian x e+(QuarticTaylorApproximation.anchor (termValue J e) : ℂ)) := by
  rw [readGaussian_congr e (GaussianRationalMonicReduction.evaluate_congr
    (scheduled_table_at m J k) (.eqRefl _))]
  exact read_scheduled m J k x e

/-- The actual scheduled Horner output meets the inner-disk precision. -/
theorem read_scheduled_error (m J k x : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1))
    (hx : ‖readGaussian x e‖ ≤ QuarticTaylorApproximation.innerRadius (termValue J e)) :
    ‖readGaussian (evaluate (ConciseIPRA.PTm.app scheduledTableF ![m,J,k]) x) e -
      (character (termValue m e) hm).LFunction
        (readGaussian x e+(QuarticTaylorApproximation.anchor (termValue J e) : ℂ))‖ ≤
      (1/2 : ℝ)^(termValue k e) := by
  rw [read_scheduled_program]
  exact computedApproximant_error _ _ _ hm (by simpa only [add_sub_cancel_right] using hx)

/-- Integral centered query corresponding to real argument two. -/
def twoQuery (J : PTm n) : PTm n :=
  ofGaussian (ComplexLogarithmRemainder.code
    (⟨two,QuarticTaylorCoefficientProgram.anchor J⟩ : ZT n) (ZT.ofNat zero)) one

theorem read_twoQuery (J : PTm n) (e : Fin n → ℕ) :
    readGaussian (twoQuery J) e = 2-(QuarticTaylorApproximation.anchor (termValue J e) : ℂ) := by
  rw [twoQuery,read_ofGaussian _ _ _ e (le_refl one),readInteger_nat,eval_zero]
  have h : termValue (one : PTm n) e = 1 := rfl
  rw [h]
  apply Complex.ext
  · simp [readInteger,QuarticTaylorCoefficientReading.eval_anchor]
  · simp

/-- At sufficient precision, the actual table has a standard-model
nonzero evaluation at the center line. -/
theorem read_scheduled_at_two_margin (m J k : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1)) (hk : 3 ≤ termValue k e) :
    1/8 ≤ ‖readGaussian (evaluate (scheduledTable m J k) (twoQuery J)) e‖ := by
  have hz : ‖(2 : ℂ)-(QuarticTaylorApproximation.anchor (termValue J e) : ℂ)‖ ≤
      QuarticTaylorApproximation.innerRadius (termValue J e) :=
    QuarticTaylorApproximation.mem_inner_disk_of_rectangle _ (by norm_num) (by norm_num)
      (by simp [abs_zero]; positivity)
  have herr := computedApproximant_error (termValue m e) (termValue J e) (termValue k e) hm hz
  have h₂ := QuarticApproximantDiskBounds.norm_at_two hm (z := 2) (by norm_num)
  have hsmall : (1/2 : ℝ)^(termValue k e) ≤ 1/8 :=
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hk).trans_eq (by norm_num)
  rw [read_scheduled,read_twoQuery,sub_add_cancel]
  have hnorm := norm_sub_norm_le ((character (termValue m e) hm).LFunction 2)
    ((computedApproximant (termValue m e) (termValue J e) (termValue k e)).eval 2)
  rw [norm_sub_rev] at hnorm
  linarith only [herr.trans hsmall,h₂,hnorm]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorScheduledTable
