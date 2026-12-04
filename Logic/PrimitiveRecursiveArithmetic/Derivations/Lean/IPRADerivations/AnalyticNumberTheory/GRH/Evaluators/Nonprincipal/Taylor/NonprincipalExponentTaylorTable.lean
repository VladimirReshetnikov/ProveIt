import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianTaylorRows
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorBudgets

/-!
# Scheduled coefficient buffer for arbitrary nonprincipal characters

The common descending polynomial representation reads the actual
exponent-based coefficient program. Its standard-model disk error
uses no further numerical character observations.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalExponentTaylorTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open StandardGaussian (readGaussian readGaussian_subst readGaussian_congr)
open StandardGaussianFiniteFolds (eval_numeral read_evaluate)
open GaussianRationalHorner (canonical canonical_congr evaluate)
open GaussianRationalSyntheticDivision (canonicalCoefficients)
open GaussianGridRootBudget (eval_shifted_eq_eval_centered)
open GaussianTaylorRows (readCoefficient)
open NonprincipalExponentCoefficient (TableMatches scheduledExponentCoefficient scheduledExponentCoefficientF
  scheduledExponentCoefficient_at scheduledExponentCoefficient_canonical scheduledExponentCoefficient_error)
open QuarticTaylorBudgets (termCountFor coefficientPrecisionFor read_termCountFor read_coefficientPrecisionFor)
open FiniteCauchyApproximation (shifted)
open QuarticTaylorApproximation (anchor terms innerRadius)
open QuarticTaylorComputedApproximation (coefficientPrecision approximant_error_of_coefficients)
open DirichletCharacter Polynomial
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pack (C q h : PTm n) : PTm n := pairT C (pairT q h)

def packedCoefficient (A J s j : PTm n) : PTm n :=
  scheduledExponentCoefficient (fstT A) (fstT (sndT A)) (sndT (sndT A)) J s j

def packedCoefficientF : PR 4 := PTm.toPR (packedCoefficient (var 0) (var 1) (var 2) (var 3) : PTm 4)

ipra_subst pack
ipra_subst packedCoefficient [NonprincipalExponentCoefficient.subst_scheduledExponentCoefficient]

theorem packed_at (A J s j : PTm n) : Γ ⊢[PRAAx]
    ConciseIPRA.PTm.app packedCoefficientF ![A,J,s,j] ≐ packedCoefficient A J s j := by
  unfold packedCoefficientF
  refine (toPR_eq (Γ := Γ) (packedCoefficient (var 0) (var 1) (var 2) (var 3) : PTm 4) ![A,J,s,j]).eqTrans ?_
  rw [subst_packedCoefficient]
  simp only [Syn.subst_var]
  exact .eqRefl _

theorem packed_at_pack (C q h J s j : PTm n) : Γ ⊢[PRAAx]
    ConciseIPRA.PTm.app packedCoefficientF ![pack C q h,J,s,j] ≐ scheduledExponentCoefficient C q h J s j := by
  refine (packed_at _ _ _ _).eqTrans ?_
  have hC : Γ ⊢[PRAAx] fstT (pack C q h) ≐ C := fst_pair _ _
  have hp : Γ ⊢[PRAAx] sndT (pack C q h) ≐ pairT q h := snd_pair _ _
  unfold packedCoefficient
  ipra_congr (scheduledExponentCoefficient (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hC,(congrFst hp).eqTrans (fst_pair _ _),(congrSnd hp).eqTrans (snd_pair _ _),
      .eqRefl _, .eqRefl _, .eqRefl _]

def scheduledTable (C q h J k : PTm n) : PTm n :=
  GaussianTaylorRows.table packedCoefficientF (termCountFor q J k) (pack C q h) J (coefficientPrecisionFor q J k)

/-- All entries of the actual buffer are canonical Gaussian rationals. -/
theorem scheduled_canonical (C q h J k : PTm n) : Γ ⊢[PRAAx] canonicalCoefficients (scheduledTable C q h J k) := by
  have hF : GaussianTaylorRows.canonicalEvaluator packedCoefficientF := by
    intro d Δ A J' s' j'
    exact canonical_congr (packed_at A J' s' j') (scheduledExponentCoefficient_canonical _ _ _ _ _ _)
  exact GaussianTaylorRows.table_canonical _ hF _ _ _ _

theorem scheduled_length (C q h J k : PTm n) :
    Γ ⊢[PRAAx] length (scheduledTable C q h J k) ≐ termCountFor q J k :=
  GaussianTaylorRows.table_length _ _ _ _ _

theorem scheduled_lookup (C q h J k i : PTm n) (hi : Γ ⊢[PRAAx] lt i (termCountFor q J k)) :
    Γ ⊢[PRAAx] entry (scheduledTable C q h J k) i ≐
      scheduledExponentCoefficient C q h J (coefficientPrecisionFor q J k) (monus (termCountFor q J k) (succ i)) :=
  (GaussianTaylorRows.lookup _ _ _ _ _ _ hi).eqTrans (packed_at_pack _ _ _ _ _ _)

private theorem read_coefficient_at (C q h J s : PTm n) (e : Fin n → ℕ) (j : ℕ) :
    readCoefficient packedCoefficientF (termValue (pack C q h) e) (termValue J e) (termValue s e) j =
      readGaussian (ConciseIPRA.PTm.app scheduledExponentCoefficientF ![C,q,h,J,s,num j]) e := by
  let T : PTm 4 := ConciseIPRA.PTm.app packedCoefficientF ![var 0,var 1,var 2,var 3]
  let σ : Fin 4 → PTm n := ![pack C q h,J,s,num j]
  have ht : Syn.subst σ T = ConciseIPRA.PTm.app packedCoefficientF ![pack C q h,J,s,num j] := by
    unfold T σ
    rw [ConciseIPRA.PTm.subst_app]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hr := readGaussian_subst T σ e
  rw [ht] at hr
  have he : (fun i => termValue (σ i) e) = ![termValue (pack C q h) e,termValue J e,termValue s e,j] := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact eval_numeral _ _
  rw [he] at hr
  unfold readCoefficient
  rw [← hr,readGaussian_congr e (packed_at_pack C q h J s (num j)),
    readGaussian_congr e (scheduledExponentCoefficient_at C q h J s (num j))]

/-- The finite polynomial represented by the actual table, in the report coordinate. -/
noncomputable def computedApproximant (C q h J k : PTm n) (e : Fin n → ℕ) : Polynomial ℂ :=
  shifted (readCoefficient packedCoefficientF (termValue (pack C q h) e) (termValue J e)
    (coefficientPrecision (termValue q e) (termValue J e) (termValue k e)))
    (anchor (termValue J e) : ℂ) (terms (termValue q e) (termValue J e) (termValue k e))

theorem read_scheduled (C q h J k x : PTm n) (e : Fin n → ℕ) :
    readGaussian (evaluate (scheduledTable C q h J k) x) e =
      (computedApproximant C q h J k e).eval (readGaussian x e+(anchor (termValue J e) : ℂ)) := by
  rw [read_evaluate,scheduledTable,GaussianTaylorRows.bufferPolynomial_eq,
    read_termCountFor,read_coefficientPrecisionFor,computedApproximant]
  rw [eval_shifted_eq_eval_centered _ (anchor (termValue J e) : ℂ),add_sub_cancel_right]

/-- The actual buffer attains the prescribed error for the analytic function
of every represented nonprincipal character, including at composite modulus. -/
theorem computedApproximant_error (C q h J k : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hc : TableMatches C q h e χ) {z : ℂ}
    (hz : ‖z-(anchor (termValue J e) : ℂ)‖ ≤ innerRadius (termValue J e)) :
    ‖(computedApproximant C q h J k e).eval z-χ.LFunction z‖ ≤ (1/2 : ℝ)^(termValue k e) := by
  refine approximant_error_of_coefficients χ hχ (termValue J e) (termValue k e) _ ?_ hz
  intro j
  let s := coefficientPrecisionFor q J k
  have hs := scheduledExponentCoefficient_error C q h J s (num j) e χ hχ hh hc
  rw [← read_coefficient_at C q h J s e j,read_coefficientPrecisionFor,eval_numeral] at hs
  exact hs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalExponentTaylorTable
