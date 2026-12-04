import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.GeneratedChangedLevelEulerGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightGridFormula

/-!
# Precision for the changed-level error guard

A common dyadic precision pays the inflated Taylor error, the divisor
Taylor error multiplied by the modulus, and the error in the computed
Euler correction. The schedule uses only the modulus, the factor
majorant, and the denominator of the required squared margin.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelGridPrecision

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic (eval_add eval_mul eval_pw eval_two holds_le)
open StandardGaussian (readGaussian)
open QuarticTaylorBudgets (strictBinaryLength read_strictBinaryLength)
open GaussianRationalMetric (qnormSq qsub)
open GaussianRationalHorner (qmul)
open RationalArgmin (rationalLE)
open RationalIntegerNormalization (normalize)
open GeneratedChangedLevelTaylorReading (squared_sample_error_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def weight (Q B : PTm n) : PTm n := one + Q + B * (Q * Q)

/-- The shared precision for squared margin denominated by V. It also
reserves the four bits required by the local unit check. -/
def precision (Q B V : PTm n) : PTm n :=
  num 4 + strictBinaryLength (V * weight Q B)

theorem precision_pays (Q B V : PTm n) :
    Γ ⊢[PRAAx] le (V * weight Q B) (pw two (precision Q B V)) := by
  let W := V * weight Q B
  have binary : Γ ⊢[PRAAx] le W (pw two (strictBinaryLength W)) :=
    le_trans (le_trans (Common.le_add_monus W one) (add_le_add_right _ le_one_two))
      (GaussianRootSchedule.binary_length_correct _).andE₁
  have stage : Γ ⊢[PRAAx] le (strictBinaryLength W) (precision Q B V) :=
    le_congr (.eqRefl _) (add_comm _ _) (le_add_right (strictBinaryLength W) (num 4))
  exact le_trans binary (pw_le_pw_exp le_one_two stage)

theorem precision_four_le (Q B V : PTm n) : Γ ⊢[PRAAx] le (num 4) (precision Q B V) :=
  le_add_right _ _

/-- A mesh resolution whose literal Taylor schedule pays this precision. -/
def resolution (Q B V : PTm n) : PTm n := pw two (precision Q B V)

/-- The standard reading of the existing grid schedule adds three bits
to the common precision at the computed dyadic resolution. -/
theorem read_resolution_sampling_precision (Q B V : PTm n) (a : Fin n → ℕ) :
    termValue (PrincipalRightGridFormula.samplingPrecisionT (resolution Q B V)) a =
      termValue (precision Q B V) a + 3 := by
  rw [PrincipalRightGridFormula.samplingPrecisionT, eval_add, eval_two, read_strictBinaryLength,
    resolution, eval_pw, eval_two, Nat.log_pow (by decide : 1 < (2 : ℕ))]
  omega

private theorem prime_count_le_modulus (Q : ℕ) (hQ : 0 < Q) :
    Q.primeFactors.card ≤ Q := by
  have subset : Q.primeFactors ⊆ Finset.Icc 1 Q := by
    intro p hp
    exact Finset.mem_Icc.2 ⟨(Nat.prime_of_mem_primeFactors hp).pos,
      Nat.le_of_dvd hQ (Nat.dvd_of_mem_primeFactors hp)⟩
  simpa using Finset.card_le_card subset

/-- Pay the exact squared error formula with the computed common
precision and the three standard grid error terms. The actual
principal and retained grid comparisons supply the norm premise. -/
theorem guard_of_scheduled_errors (r t c Q B U V k l s : PTm n) (a : Fin n → ℕ)
    (hQ : 0 < termValue Q a) (hV : 0 < termValue V a) (hU : 0 < termValue U a)
    (hk : termValue (precision Q B V) a ≤ termValue k a)
    (hl : termValue (precision Q B V) a ≤ termValue l a)
    (hs : termValue (precision Q B V) a ≤ termValue s a)
    (error : ‖readGaussian r a - readGaussian t a * readGaussian c a‖ ≤
      (1 / 2 : ℝ)^(termValue l a) +
        (termValue B a : ℝ) * (((termValue Q a).primeFactors.card : ℝ) *
          (1 / 2 : ℝ)^(termValue s a) * termValue Q a) +
        (1 / 2 : ℝ)^(termValue k a) * termValue Q a) :
    naturalTerms.Holds (rationalLE (qnormSq (qsub r (qmul t c))) (normalize (ZT.ofNat U) V)) a := by
  let q : ℝ := termValue Q a
  let b : ℝ := termValue B a
  let v : ℝ := termValue V a
  let W : ℝ := 1 + q + b * (q * q)
  let p := termValue (precision Q B V) a
  let δ : ℝ := (1 / 2 : ℝ)^p
  have hv : 0 < v := Nat.cast_pos.2 hV
  have hvone : 1 ≤ v := by
    change (1 : ℝ) ≤ (termValue V a : ℝ)
    exact_mod_cast (show 1 ≤ termValue V a from hV)
  have huone : (1 : ℝ) ≤ termValue U a := by exact_mod_cast hU
  have qnonneg : 0 ≤ q := Nat.cast_nonneg _
  have bnonneg : 0 ≤ b := Nat.cast_nonneg _
  have δnonneg : 0 ≤ δ := by positivity
  have payments := (holds_le _ _ a).1 (naturalTerms_sound (precision_pays (Γ := []) Q B V) a (by simp))
  have hpow : v * W ≤ (2 : ℝ)^p := by
    dsimp only [p, v, W, q, b]
    unfold weight at payments
    simp only [eval_mul, eval_add, eval_two, eval_pw,
      show termValue (one : PTm n) a = 1 from rfl] at payments
    exact_mod_cast payments
  have comparison : δ * W ≤ 1 / v := by
    apply (le_div_iff₀ hv).2
    dsimp only [δ]
    rw [one_div, inv_pow]
    rw [show ((2 : ℝ)^p)⁻¹ * W * v = (v * W) / (2 : ℝ)^p by ring]
    exact (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^p)).2 (by simpa only [_root_.one_mul] using hpow)
  have small {j : ℕ} (hj : p ≤ j) : (1 / 2 : ℝ)^j ≤ δ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  have card : ((termValue Q a).primeFactors.card : ℝ) ≤ q := by
    change ((termValue Q a).primeFactors.card : ℝ) ≤ (termValue Q a : ℝ)
    exact_mod_cast prime_count_le_modulus _ hQ
  have weightBound :
      ‖readGaussian r a - readGaussian t a * readGaussian c a‖ ≤ δ * W := by
    refine error.trans ?_
    have upper := _root_.add_le_add (_root_.add_le_add (small hl)
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul card (small hs) (by positivity) qnonneg) qnonneg) bnonneg))
      (mul_le_mul_of_nonneg_right (small hk) qnonneg)
    exact upper.trans_eq (by dsimp only [W]; ring)
  have radius := weightBound.trans comparison
  apply squared_sample_error_guard r t c U V a hV
  refine (pow_le_pow_left₀ (norm_nonneg _) radius 2).trans ?_
  change (1 / v)^2 ≤ (termValue U a : ℝ) / v
  have unit : 1 / v ≤ 1 := (div_le_iff₀ hv).2 (by simpa only [_root_.one_mul] using hvone)
  calc
    _ ≤ 1 / v := by rw [pow_two]; simpa only [_root_.one_mul] using
      mul_le_mul_of_nonneg_right unit (by positivity : 0 ≤ 1 / v)
    _ ≤ _ := div_le_div_of_nonneg_right huone hv.le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelGridPrecision
