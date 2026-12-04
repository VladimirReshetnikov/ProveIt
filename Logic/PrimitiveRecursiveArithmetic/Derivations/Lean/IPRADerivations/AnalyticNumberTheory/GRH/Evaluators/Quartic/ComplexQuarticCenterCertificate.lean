import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticBoxCover
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticCauchyReading
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianDistance

/-!
# Construct the original quartic center certificate from a finite margin

At zero displacement the compiled phase budget still pays two rounding
errors. Its ratio is exactly (2(4m+1)/2^t), which must be charged
together with the tail from the compiled Cauchy name.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticCenterCertificate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open StandardArithmetic
open ComplexQuarticBoxCover (centerGuard)
open ComplexQuarticCauchyName (precision stageValue)
open ComplexQuarticCauchyReading (Valid eval_source standardCost eval_errorConstant read_stageValue)
open ComplexQuarticNameMargin (guards cutoff marginNumerator marginDenominator)
open ComplexQuarticRectangle (rectangleNumerator rectangleDenominator)
open ComplexQuarticTableReading (argument standardPrefix periodCutoff dyadicPrefix_LFunction_error)
open QuarticCharacterReading (character eval_qchP)
open GaussianCoefficientNameBounds (unit)
open StandardGaussian (readGaussian)

def centerCost (m R : ℕ) : ℕ := 2*(4*m+1)+(2*standardCost m R+4*(4*m+1))

private theorem eval_unit {k : ℕ} (s : PTm k) (e : Fin k → ℕ) : termValue (unit s) e = 2^termValue s e := by
  simp only [GaussianCoefficientNameBounds.unit, eval_pw, eval_two]

private theorem eval_three {k : ℕ} (e : Fin k → ℕ) : termValue (num 3) e = 3 := rfl

private theorem eval_center_budgets (t m a b tpos tneg den R D : ℕ) :
    let e : Fin 9 → ℕ := ![t,m,a,b,tpos,tneg,den,R,D]
    let f := marginNumerator (var 0) (var 1) (var 3) zero zero (var 6) (var 7)
    let g := marginDenominator (var 0) (var 3) (var 6)
    termValue f e = centerCost m R * (den*(2^(3*t))*(2^(3*t)))*(b*(2^(3*t))) ∧
      termValue g e = (den*(2^(3*t))*(2^(3*t)))*(b*(2^(3*t)))*2^t := by
  dsimp only
  simp only [marginNumerator, marginDenominator, rectangleNumerator, rectangleDenominator, cutoff,
    ComplexQuarticOrdinate.phaseBudget, ComplexQuarticExponent.exponentBudget, precision,
    eval_unit, eval_errorConstant, eval_qchP, eval_add, eval_mul, eval_zero, eval_two, eval_three, eval_var,
    Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  constructor
  · change (4*m+1)*2^(2*t)*(den*(2^(3*t)+2^(3*t))*(b*2^(3*t)))*2^t +
        (2*standardCost m R+4*(4*m+1))*(den*2^(3*t)*2^(3*t)*(b*2^(3*t))) = _
    rw [show 2*t = t*2 by omega, show 3*t = t*3 by omega, pow_mul, pow_mul, centerCost]
    ring
  · rfl

/-- A valid center with paid cutoff, paid budget and a large enough actual
L-function norm satisfies the literal finite center guard. -/
theorem center_guard_of_margin (t m a b tpos tneg den R D : ℕ) (B : ℝ)
    (hv : Valid m a b tpos tneg den R) (hD : 0 < D) (hB : ‖argument a b tpos tneg den‖ ≤ B)
    (hR : R ≤ periodCutoff (4*m+1) t) (hbudget : centerCost m R*D ≤ 2^t)
    (herror : 2*(4*m+1 : ℕ)*(B+1)*(D : ℝ) ≤ (2 : ℝ)^t)
    (hmargin : (3 : ℝ)/D ≤ ‖(character m hv.1).LFunction (argument a b tpos tneg den)‖) :
    centerGuard t m a b tpos tneg den R D := by
  let e : Fin 9 → ℕ := ![t,m,a,b,tpos,tneg,den,R,D]
  change (naturalTerms).Holds
    (guards (var 0) (var 1) (var 2) (var 3) zero zero (var 4) (var 5) (var 4) (var 5)
      (var 6) (var 7) zero (var 8)) e
  unfold guards
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (eval_source _ _ _ _ _ _ _ e).2
    simp only [eval_add,eval_zero,Nat.add_zero,eval_var]
    exact hv
  · exact (holds_le _ _ e).2 hD
  · exact (holds_le _ _ e).2 (Nat.le_refl _)
  · apply (holds_le _ _ e).2
    simp [ComplexQuarticOrdinate.ordinateGap, Foundations.GapDecision.zabs, Probability.Variance.ad,
      eval_zero, eval_add, eval_monus, Nat.add_comm]
  · apply (holds_le _ _ e).2
    simp only [Foundations.GapDecision.zabs, Probability.Variance.ad, eval_add, eval_monus, eval_mul, eval_var]
    exact hv.2.2.2.2
  · apply (holds_le _ _ e).2
    simp only [eval_mul, eval_zero, Nat.mul_zero, Nat.zero_le]
  · apply (holds_le _ _ e).2
    simp only [cutoff, eval_mul, eval_qchP, eval_unit, eval_two, eval_var]
    change R ≤ (4*m+1)*2^(2*t)
    rwa [Nat.mul_comm 2 t, pow_mul, ← periodCutoff]
  · apply (holds_le _ _ e).2
    obtain ⟨hf, hg⟩ := eval_center_budgets t m a b tpos tneg den R D
    rw [eval_mul]
    dsimp only [e]
    rw [hf, hg, eval_var]
    change centerCost m R * (den*2^(3*t)*2^(3*t)) * (b*2^(3*t)) * D ≤
      (den*2^(3*t)*2^(3*t)) * (b*2^(3*t)) * 2^t
    calc
      _ = (den * 2^(3*t) * 2^(3*t) * (b * 2^(3*t))) * (centerCost m R * D) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hbudget
  · refine StandardGaussianDistance.lower_complete _ _ _ e ?_ ?_
    · exact hD
    rw [read_stageValue]
    change (2 : ℝ)/D ≤ ‖standardPrefix (periodCutoff (4*m+1) t) (t+t+t) (t+t+t) m a b tpos tneg den‖
    have hb : 0 < (b : ℝ) := by exact_mod_cast hv.2.1
    have hhalf : 1/2 ≤ ComplexQuarticTableReading.realArgument a b := by
      unfold ComplexQuarticTableReading.realArgument
      apply (le_div_iff₀ hb).2
      have : (b : ℝ) ≤ 2 * a := by exact_mod_cast hv.2.2.1
      linarith
    have herr := dyadicPrefix_LFunction_error t m a b tpos tneg den hv.1 hv.2.1 hv.2.2.2.1 hhalf hB
    have pay : 2*(4*m+1 : ℕ)*(B+1)/(2 : ℝ)^t ≤ 1/(D : ℝ) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      simpa using herror
    have hdiff : ‖(character m hv.1).LFunction (argument a b tpos tneg den)‖ -
        ‖standardPrefix (periodCutoff (4*m+1) t) (t+t+t) (t+t+t) m a b tpos tneg den‖ ≤ 1/(D : ℝ) :=
      (norm_sub_norm_le _ _).trans (herr.trans pay)
    have hp : (3 : ℝ)/D = 2/D+1/D := by ring
    rw [hp] at hmargin
    linarith

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticCenterCertificate
