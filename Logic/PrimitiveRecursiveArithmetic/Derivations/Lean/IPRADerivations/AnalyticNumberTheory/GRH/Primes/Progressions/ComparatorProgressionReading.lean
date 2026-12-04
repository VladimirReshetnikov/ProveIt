import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.ComparatorHarmonicProgressions
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.PrimePowerCutoffTableReading
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.LiteralPrimeProductReading
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardEuclideanReading
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.HarmonicLogReading

/-!
# Standard reading of the actual comparator progression weights

Both finite weights are indexed by exactly the prime and positive exponent
pairs in the report. The harmonic weight is a difference of two explicit
integer sums at a single denominator.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComparatorProgressionReading

open_ipra
open scoped BigOperators
open Riemann.RiemannIPRA (termValue)
open StandardArithmetic
open StandardGaussianFiniteFolds (eval_numeral)
open StandardEuclideanReading (eval_eqb)
open LiteralPrimeProductReading (eval_blog)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.Analysis.Products (fact)
open HarmonicLogReading (eval_harmonic_sum read_scaled_harmonic harmonic_gap_log_bounds)
open PrimePowerCutoffTable (cutoffTable retainedCount)
open PrimePowerCutoffTableReading (read_cutoff_sum)
open OneSidedCharacterTransfer (primePowerIndices)
open ComparatorProgressionWeights (progressionBody progressionWeight progression_body_at)
open ComparatorHarmonicProgressions (harmonicBody harmonicWeight harmonic_body_at)

variable {n : ℕ}

/-- The ordinary natural number represented by the harmonic numerator. -/
def harmonicNumerator (M p F : ℕ) : ℕ :=
  (∑ i ∈ Finset.range (M*p), F/(i+1)) - ∑ i ∈ Finset.range M, F/(i+1)

/-- Exact numerical value of the common-mesh harmonic numerator. -/
theorem read_harmonic_numerator (M p F : PTm n) (e : Fin n → ℕ) :
    termValue (harmonicLogNumerator M p F) e =
      harmonicNumerator (termValue M e) (termValue p e) (termValue F e) := by
  rw [harmonicLogNumerator, eval_monus, eval_harmonic_sum, eval_harmonic_sum, eval_mul]
  rfl

private theorem read_residue (a r : PTm n) (e : Fin n → ℕ) (hr : 0 < termValue r e) :
    termValue (eqb (rem (monus a one) r) zero) e =
      if (termValue a e - 1) % termValue r e = 0 then 1 else 0 := by
  rw [eval_eqb, eval_rem _ _ _ hr, eval_monus, eval_zero, show termValue (one : PTm n) e = 1 from rfl]

private theorem read_weight_sum (T : PTm 2) (z y : PTm n) (e : Fin n → ℕ) (w : ℕ → ℕ → ℕ)
    (h : ∀ i : ℕ,
      let row := entry (cutoffTable y) (num i)
      termValue (inst2 T (num i) z) e = w (termValue (fstT row) e) (termValue (sndT row) e)) :
    termValue (ap2 (sumF T) (retainedCount y) z) e =
      ∑ pk ∈ primePowerIndices (termValue y e), w pk.1 (pk.1^pk.2) := by
  rw [eval_sumF, ← read_cutoff_sum y e w]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [eval_inst2, eval_numeral] using h i

/-- The actual harmonic table is the explicit prime-power sum in the
selected residue. -/
theorem read_harmonic_progression (M F y r : PTm n) (e : Fin n → ℕ) (hr : 0 < termValue r e) :
    termValue (harmonicWeight M F y r) e =
      ∑ pk ∈ primePowerIndices (termValue y e),
        if (pk.1^pk.2-1) % termValue r e = 0
        then harmonicNumerator (termValue M e) pk.1 (termValue F e) else 0 := by
  unfold harmonicWeight
  refine read_weight_sum harmonicBody _ y e (fun p a =>
    if (a-1) % termValue r e = 0 then harmonicNumerator (termValue M e) p (termValue F e) else 0) ?_
  intro i
  dsimp only
  rw [StandardArithmetic.eval_eq e (harmonic_body_at (num i) M F (cutoffTable y) r), eval_mul,
    read_harmonic_numerator, read_residue _ _ _ hr]
  split <;> first | rfl | simp only [Nat.mul_one]

/-- The actual dyadic table uses the same prime powers and residue as the
harmonic table. -/
theorem read_dyadic_progression (D y r : PTm n) (e : Fin n → ℕ) (hr : 0 < termValue r e) :
    termValue (progressionWeight D y r) e =
      ∑ pk ∈ primePowerIndices (termValue y e),
        if (pk.1^pk.2-1) % termValue r e = 0
        then Nat.log 2 (pk.1^termValue D e) else 0 := by
  unfold progressionWeight
  refine read_weight_sum progressionBody _ y e (fun p a =>
    if (a-1) % termValue r e = 0 then Nat.log 2 (p^termValue D e) else 0) ?_
  intro i
  dsimp only
  rw [StandardArithmetic.eval_eq e (progression_body_at (num i) D (cutoffTable y) r), eval_mul, eval_blog, eval_pw,
    read_residue _ _ _ hr]
  split <;> first | rfl | simp only [Nat.mul_one]

/-- At a factorial horizon the normalized numerator underestimates the
real logarithm by at most the reciprocal of its mesh. -/
theorem normalized_harmonic_numerator_bounds (M p L : PTm n) (e : Fin n → ℕ)
    (hM : 0 < termValue M e) (hp : 0 < termValue p e)
    (hL : termValue M e * termValue p e ≤ termValue L e) :
    let F := fact L
    let X := (termValue (harmonicLogNumerator M p F) e : ℝ) / termValue F e
    0 ≤ X ∧ X ≤ Real.log (termValue p e) ∧ Real.log (termValue p e) ≤ X + 1/(termValue M e : ℝ) := by
  let F := fact L
  let X := (termValue (harmonicLogNumerator M p F) e : ℝ) / termValue F e
  have hMP : termValue M e ≤ termValue M e*termValue p e := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (termValue M e) (Nat.succ_le_of_lt hp)
  have hs : termValue (S M F) e ≤ termValue (S (M*p) F) e := by
    simp only [eval_harmonic_sum, eval_mul]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMP) (fun _ _ _ => Nat.zero_le _)
  have h₁ := read_scaled_harmonic (M*p) L e (by rwa [eval_mul])
  have h₀ := read_scaled_harmonic M L e (hMP.trans hL)
  have hf : (termValue F e : ℝ) ≠ 0 := by
    rw [show termValue F e = (termValue L e).factorial from eval_factF L zero e]
    positivity
  have hX : X = (harmonic (termValue M e*termValue p e) : ℝ) - harmonic (termValue M e) := by
    dsimp only [X]
    rw [harmonicLogNumerator, eval_monus, Nat.cast_sub hs, h₁, h₀, eval_mul, ← mul_sub,
      show ((termValue L e).factorial : ℝ) = termValue F e by rw [eval_factF L zero e]]
    field_simp
  change 0 ≤ X ∧ X ≤ Real.log (termValue p e) ∧ Real.log (termValue p e) ≤ X + 1/(termValue M e : ℝ)
  rw [hX]
  have h := harmonic_gap_log_bounds (termValue p e) (termValue M e) hp hM
  exact ⟨h.1, h.2.1, by linarith only [h.2.2]⟩

/-- The real Chebyshev sum over prime powers in the selected residue. -/
noncomputable def logarithmicProgression (y r : ℕ) : ℝ :=
  ∑ pk ∈ primePowerIndices y,
    if (pk.1^pk.2-1) % r = 0 then Real.log (pk.1 : ℝ) else 0

/-- Standard-model error bound for the literal harmonic progression. The
mesh error is charged once per retained prime-power pair. -/
theorem normalized_harmonic_progression_bounds (M L y r : PTm n) (e : Fin n → ℕ)
    (hM : 0 < termValue M e) (hr : 0 < termValue r e)
    (hL : termValue M e * termValue y e ≤ termValue L e) :
    let F := fact L
    let X := (termValue (harmonicWeight M F y r) e : ℝ) / termValue F e
    let P := logarithmicProgression (termValue y e) (termValue r e)
    X ≤ P ∧ P ≤ X + ((primePowerIndices (termValue y e)).card : ℝ) / termValue M e := by
  let F := fact L
  let X := (termValue (harmonicWeight M F y r) e : ℝ) / termValue F e
  let P := logarithmicProgression (termValue y e) (termValue r e)
  let S := primePowerIndices (termValue y e)
  let w (pk : ℕ × ℕ) : ℝ := if (pk.1^pk.2-1) % termValue r e = 0 then
    (harmonicNumerator (termValue M e) pk.1 (termValue F e) : ℝ) / termValue F e else 0
  let a (pk : ℕ × ℕ) : ℝ :=
    if (pk.1^pk.2-1) % termValue r e = 0 then Real.log (pk.1 : ℝ) else 0
  have hX : X = ∑ pk ∈ S, w pk := by
    dsimp only [X]
    rw [read_harmonic_progression _ _ _ _ e hr, Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro pk _
    unfold w
    split <;> simp_all only [Nat.cast_zero, zero_div]
  have hpoint (pk : ℕ × ℕ) (hk : pk ∈ S) :
      w pk ≤ a pk ∧ a pk ≤ w pk + 1/(termValue M e : ℝ) := by
    obtain ⟨hy, _, hp, _, _⟩ := OneSidedCharacterTransfer.mem_primePowerIndices.mp hk
    have hp' : 0 < termValue (num pk.1 : PTm n) e := by simpa only [eval_numeral] using hp.pos
    have hL' : termValue M e * termValue (num pk.1 : PTm n) e ≤ termValue L e := by
      rw [eval_numeral]
      exact (Nat.mul_le_mul_left (termValue M e) hy).trans hL
    have h := normalized_harmonic_numerator_bounds M (num pk.1) L e hM hp' hL'
    simp only [read_harmonic_numerator, eval_numeral] at h
    by_cases hd : (pk.1^pk.2-1) % termValue r e = 0
    · simpa only [w, a, if_pos hd] using h.2
    · simpa only [w, a, if_neg hd] using
        (show (0 : ℝ) ≤ 0 ∧ 0 ≤ 0 + 1/(termValue M e : ℝ) from ⟨le_rfl, by positivity⟩)
  have hlo : (∑ pk ∈ S, w pk) ≤ ∑ pk ∈ S, a pk :=
    Finset.sum_le_sum (fun pk hpk => (hpoint pk hpk).1)
  have hhi : (∑ pk ∈ S, a pk) ≤ ∑ pk ∈ S, (w pk + 1/(termValue M e : ℝ)) :=
    Finset.sum_le_sum (fun pk hpk => (hpoint pk hpk).2)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div] at hhi
  change X ≤ P ∧ P ≤ X + (S.card : ℝ)/termValue M e
  rw [hX]
  exact ⟨hlo, hhi⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComparatorProgressionReading
