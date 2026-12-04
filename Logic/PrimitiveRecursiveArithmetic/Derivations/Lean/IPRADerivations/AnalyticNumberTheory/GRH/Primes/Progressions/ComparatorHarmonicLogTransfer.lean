import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.ComparatorProgressionReading
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedReportScale
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.ComparatorHarmonicSmallDivisors
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardBoundedNumerals
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.WiderBoxReportEndpoint

/-!
# Transfer from Chebyshev estimates to the harmonic comparator

Character orthogonality gives the signed Chebyshev estimate for a single
divisor progression. The standard-model readback below pays the harmonic
mesh error at both cutoffs before supplying the actual integer formula.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComparatorHarmonicLogTransfer

open_ipra
open scoped BigOperators
open ArithmeticFunction
open Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic
open StandardGaussianFiniteFolds (eval_numeral)
open LeanProofs.IPRA.Analysis.Products (fact)
open LiteralPrimeProductReading (eval_blog eval_isqrt)
open OneSidedCharacterTransfer (primePowerSum primePowerIndices principalCoefficient sum_primePowers
  cast_eq_one_iff_dvd character_difference_le)
open ComparatorHarmonicProgressions (harmonicWeight harmonicUnit
  comparatorHarmonicAllowance)
open ComparatorDyadicWeights (comparatorWeightPrecision)
open ComparatorProgressionReading (logarithmicProgression normalized_harmonic_progression_bounds)
open PrimePowerCutoffTable (retainedCount shift_retainedCount)
open PrimePowerCutoffTableReading (read_cutoff_sum)
open OneSidedReportScale (reportL)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bounded_reflection)
open LeanProofs.IPRA.AnalyticNumberTheory.DivisorSplit (pos_of_dvd)
open StandardBoundedNumerals (prove_bounded_at_numerals)
open WiderBoxReportEndpoint (ReportWiderBoxesZeroFree hasCharacterBounds_at_counted_precision)

variable {k : ℕ}

/-- The full character sum at one modulus is the totient times the actual
Chebyshev column, with the residue test used by the comparator. -/
theorem character_sum_eq_progression (q y : ℕ) (hq : 0 < q) :
    (∑ χ : DirichletCharacter ℂ q, primePowerSum χ y) =
      (q.totient : ℂ) * (logarithmicProgression y q : ℂ) := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  calc
    _ = ∑ a ∈ (Finset.range (y+1)).filter IsPrimePow,
          if (a-1)%q = 0 then (q.totient : ℂ) * (Real.log (a.minFac : ℝ) : ℂ) else 0 := by
      unfold primePowerSum
      rw [Finset.sum_comm, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_mul]
      by_cases ha : IsPrimePow a
      · rw [if_pos ha, DirichletCharacter.sum_characters_eq, vonMangoldt_apply, if_pos ha]
        simp only [cast_eq_one_iff_dvd a q ha.one_lt.le, Nat.dvd_iff_mod_eq_zero]
        split <;> simp
      · simp [ha, vonMangoldt_eq_zero_iff.mpr ha]
    _ = ∑ pk ∈ primePowerIndices y,
          if (pk.1^pk.2-1)%q = 0 then (q.totient : ℂ) * (Real.log (pk.1 : ℝ) : ℂ) else 0 :=
      (sum_primePowers y fun p a =>
        if (a-1)%q = 0 then (q.totient : ℂ) * (Real.log (p : ℝ) : ℂ) else 0).symm
    _ = _ := by
      unfold logarithmicProgression
      rw [Complex.ofReal_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro pk _
      split <;> simp_all

/-- Centered character estimates at the two cutoffs for a single modulus. -/
def HasModulusCharacterBounds (q n : ℕ) (C L : ℝ) : Prop :=
  ∀ (χ : DirichletCharacter ℂ q) (y : ℕ), y = n ∨ y = 2*n →
    ‖primePowerSum χ y - principalCoefficient χ * (y : ℂ)‖ ≤ C * Real.sqrt y * L^2

/-- Dividing by the positive totient gives a bound for one progression
with the same constant as for an individual character difference. -/
theorem logarithmic_progression_difference_le (n q : ℕ) (C L : ℝ)
    (hqpos : 0 < q) (h : HasModulusCharacterBounds q n C L) :
    |logarithmicProgression (2*n) q - 2 * logarithmicProgression n q| ≤
      C*(2+Real.sqrt 2)*Real.sqrt n*L^2 := by
  classical
  let K := C*(2+Real.sqrt 2)*Real.sqrt n*L^2
  letI : NeZero q := ⟨hqpos.ne'⟩
  have pair (χ : DirichletCharacter ℂ q) : ‖primePowerSum χ (2*n) - 2*primePowerSum χ n‖ ≤ K :=
    character_difference_le χ n C L (h χ n (.inl rfl)) (h χ (2*n) (.inr rfl))
  have hsum : ‖∑ χ : DirichletCharacter ℂ q, (primePowerSum χ (2*n) - 2*primePowerSum χ n)‖ ≤
      (q.totient : ℝ)*K := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun χ _ => pair χ).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  have heq : (∑ χ : DirichletCharacter ℂ q, (primePowerSum χ (2*n) - 2*primePowerSum χ n)) =
      (q.totient : ℂ) * ((logarithmicProgression (2*n) q - 2*logarithmicProgression n q : ℝ) : ℂ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, character_sum_eq_progression _ _ hqpos,
      character_sum_eq_progression _ _ hqpos]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [heq, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at hsum
  exact le_of_mul_le_mul_left hsum (by exact_mod_cast Nat.totient_pos.mpr hqpos)

private theorem read_retained_count (y : PTm k) (e : Fin k → ℕ) :
    termValue (retainedCount y) e = (primePowerIndices (termValue y e)).card := by
  simpa using read_cutoff_sum y e (fun _ _ => (1 : ℕ))

private theorem normalized_comparisons (a b p q ea eb c allowance : ℝ)
    (ha : a ≤ p ∧ p ≤ a+ea) (hb : b ≤ q ∧ q ≤ b+eb)
    (hea : ea ≤ 1/2) (heb : eb ≤ 1) (hpay : c/2 ≤ allowance)
    (h : |q-2*p|+1 ≤ c/2) :
    b ≤ 2*a+allowance ∧ 2*a ≤ b+allowance := by
  constructor
  · linarith only [ha.2, hb.1, hea, hpay, h, le_abs_self (q-2*p)]
  · linarith only [ha.1, hb.2, heb, hpay, h, neg_le_abs (q-2*p)]

set_option maxHeartbeats 200000 in
/-- If the dyadic precision covers the two retained row counts, the mesh
loss in either signed comparison is at most one. The harmonic numerator
for two pays at least half of the integer allowance. -/
theorem holds_harmonicGap_of_logarithmic_bound (D y r C : PTm k) (e : Fin k → ℕ)
    (hy : 0 < termValue y e) (hr : 0 < termValue r e) (hD : 0 < termValue D e)
    (hrows : termValue (retainedCount y + retainedCount (num 2*y)) e ≤ termValue D e)
    (h : |logarithmicProgression (2*termValue y e) (termValue r e) -
        2*logarithmicProgression (termValue y e) (termValue r e)| + 1 ≤ (termValue C e : ℝ)/2) :
    naturalTerms.Holds (ComparatorHarmonicProgressions.harmonicProgressionGap D y r C) e := by
  let X := num 2*y
  let M := harmonicDyadicMesh X D
  let L := harmonicDyadicHorizon X D
  let F := fact L
  let U := harmonicUnit X D
  let A := harmonicWeight M F y r
  let B := harmonicWeight M F X r
  have hX : termValue X e = 2*termValue y e := by simp only [X, eval_mul, eval_numeral]
  have hX₂ : 2 ≤ termValue X e := by omega
  have hMnum : termValue M e = 2*(termValue D e+(Nat.log 2 (termValue X e^termValue D e)).succ) := by
    simp only [M, harmonicDyadicMesh, eval_mul, eval_add, eval_succ, eval_blog, eval_pw, eval_numeral]
  have hLnum : termValue L e = termValue M e*2^(Nat.log 2 (termValue X e^termValue D e)).succ := by
    simp only [L, harmonicDyadicHorizon, eval_mul, eval_pw, eval_numeral, eval_succ, eval_blog, M]
  have hM : 0 < termValue M e := by omega
  have hMrows : 2*(termValue (retainedCount y) e+termValue (retainedCount X) e) ≤ termValue M e := by
    change termValue (retainedCount y + retainedCount X) e ≤ termValue D e at hrows
    rw [eval_add] at hrows
    omega
  have hXp : termValue X e ≤ termValue X e^termValue D e := by
    calc
      _ = termValue X e^1 := by rw [pow_one]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hD
  have hXL : termValue M e*termValue X e ≤ termValue L e := by
    rw [hLnum]
    exact Nat.mul_le_mul_left _ (hXp.trans (Nat.lt_pow_succ_log_self (by decide) _).le)
  have hyL : termValue M e*termValue y e ≤ termValue L e :=
    (Nat.mul_le_mul_left _ (by omega)).trans hXL
  let u := le one M
  let v := le (M*num 2) L
  have hu : naturalTerms.Holds u e := (holds_le _ _ e).2 (by simpa only [eval_succ, eval_zero, Nat.zero_add] using Nat.succ_le_of_lt hM)
  have hv : naturalTerms.Holds v e := (holds_le _ _ e).2 (by
    simpa only [eval_mul, eval_numeral] using (Nat.mul_le_mul_left (termValue M e) hX₂).trans hXL)
  have unit := harmonic_dyadic_unit_bounds (Γ := [v,u]) Prf.hyp1 Prf.hyp0
  have unitBound : termValue F e ≤ 2*termValue U e := by
    have lhs := (holds_le _ _ e).1 (naturalTerms_sound unit.andE₁ e (by
      intro φ hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact hv
      · exact hu))
    simpa only [F, U, harmonicUnit, M, L, eval_mul, eval_numeral] using lhs
  have hF : (0 : ℝ) < termValue F e := by
    rw [show termValue F e = (termValue L e).factorial from eval_factF L zero e]
    positivity
  have half : (1 : ℝ)/2 ≤ (termValue U e : ℝ)/termValue F e := by
    have unitR : (termValue F e : ℝ) ≤ 2*termValue U e := by exact_mod_cast unitBound
    apply (le_div_iff₀ hF).2
    linarith only [unitR]
  have pay : (termValue C e : ℝ)/2 ≤ (termValue C e : ℝ)*((termValue U e : ℝ)/termValue F e) := by
    simpa only [_root_.mul_one_div] using mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (termValue C e))
  have lo := normalized_harmonic_progression_bounds M L y r e hM hr hyL
  have hi := normalized_harmonic_progression_bounds M L X r e hM hr hXL
  dsimp only at lo hi
  rw [← read_retained_count y e] at lo
  rw [← read_retained_count X e] at hi
  rw [hX] at hi
  have hMreal : (0 : ℝ) < termValue M e := by exact_mod_cast hM
  have hrowsReal : (2 : ℝ)*(termValue (retainedCount y) e+termValue (retainedCount X) e) ≤
      termValue M e := by exact_mod_cast hMrows
  have hNy : (0 : ℝ) ≤ termValue (retainedCount y) e := Nat.cast_nonneg _
  have hNx : (0 : ℝ) ≤ termValue (retainedCount X) e := Nat.cast_nonneg _
  have hsmall : (termValue (retainedCount y) e : ℝ)/termValue M e ≤ 1/2 :=
    (div_le_iff₀ hMreal).2 (by linarith only [hrowsReal, hNx])
  have hlarge : (termValue (retainedCount X) e : ℝ)/termValue M e ≤ 1 :=
    (div_le_iff₀ hMreal).2 (by linarith only [hrowsReal, hNy, hNx])
  have sides := normalized_comparisons _ _ _ _ _ _ _ _ lo hi hsmall hlarge pay h
  have hforward : (termValue B e : ℝ)/termValue F e ≤
      2*((termValue A e : ℝ)/termValue F e)+(termValue C e : ℝ)*((termValue U e : ℝ)/termValue F e) := sides.1
  have hbackward : 2*((termValue A e : ℝ)/termValue F e) ≤
      (termValue B e : ℝ)/termValue F e+(termValue C e : ℝ)*((termValue U e : ℝ)/termValue F e) := sides.2
  rw [← _root_.mul_div_assoc, ← _root_.mul_div_assoc, ← add_div] at hforward
  rw [← _root_.mul_div_assoc, ← _root_.mul_div_assoc, ← add_div] at hbackward
  change naturalTerms.Holds (le B (num 2*A+C*U)) e ∧ naturalTerms.Holds (le (num 2*A) (B+C*U)) e
  refine ⟨(holds_le _ _ e).2 ?_, (holds_le _ _ e).2 ?_⟩
  · simp only [eval_add, eval_mul, eval_numeral]
    exact_mod_cast (div_le_div_iff_of_pos_right hF).mp hforward
  · simp only [eval_add, eval_mul, eval_numeral]
    exact_mod_cast (div_le_div_iff_of_pos_right hF).mp hbackward

/-- At the report scale there is at least one full unit of slack after
allocating half the harmonic allowance to the real Chebyshev estimate. -/
theorem report_logarithmic_budget (n q : ℕ) (hq : 0 < q)
    (h : HasModulusCharacterBounds q n 6500 (reportL n : ℝ)) :
    |logarithmicProgression (2*n) q - 2*logarithmicProgression n q| + 1 ≤
      (45500*((n.sqrt : ℝ)+1)*(reportL n : ℝ)^2)/2 := by
  let T : ℝ := ((n.sqrt : ℝ)+1)*(reportL n : ℝ)^2
  have hL : (1 : ℝ) ≤ reportL n := by
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le (Nat.log 2 (2*n))))
  have hs : (0 : ℝ) ≤ n.sqrt := Nat.cast_nonneg _
  have hT : 1 ≤ T := by
    dsimp only [T]
    have Lsq : (1 : ℝ) ≤ (reportL n : ℝ)^2 := by nlinarith only [hL]
    nlinarith only [hs, Lsq, mul_nonneg hs (sq_nonneg (reportL n : ℝ))]
  have h₂ : Real.sqrt 2 ≤ (29 : ℝ)/20 := (Real.sqrt_le_iff).2 (by norm_num)
  have hCoef : (6500 : ℝ)*(2+Real.sqrt 2) ≤ 22425 := by linarith only [h₂]
  have hCoefPos : 0 ≤ (6500 : ℝ)*(2+Real.sqrt 2) := by positivity
  have hRoot : Real.sqrt n ≤ (n.sqrt : ℝ)+1 := by
    refine (Real.sqrt_le_iff).2 ⟨by linarith only [hs], ?_⟩
    exact_mod_cast (Nat.lt_succ_sqrt' n).le
  have hProd : 6500*(2+Real.sqrt 2)*Real.sqrt n*(reportL n : ℝ)^2 ≤ 22425*T := by
    calc
      _ ≤ 6500*(2+Real.sqrt 2)*((n.sqrt : ℝ)+1)*(reportL n : ℝ)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRoot hCoefPos) (sq_nonneg _)
      _ ≤ 22425*((n.sqrt : ℝ)+1)*(reportL n : ℝ)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef (by linarith only [hs])) (sq_nonneg _)
      _ = _ := by dsimp only [T]; ring
  have hCharacters := logarithmic_progression_difference_le n q 6500 (reportL n : ℝ) hq h
  have hBudget : 22425*T+1 ≤ 45500*T/2 := by linarith only [hT]
  have hDone : |logarithmicProgression (2*n) q - 2*logarithmicProgression n q|+1 ≤ 45500*T/2 := by
    calc
      _ ≤ 22425*T+1 := by linarith only [hCharacters.trans hProd]
      _ ≤ _ := hBudget
  convert hDone using 1
  dsimp only [T]
  ring

/-- The literal report precision and allowance give the harmonic comparator
column in the standard model for every divisor at these inputs. -/
theorem holds_report_harmonicGap_of_characterBounds (d t r : ℕ) (hr : 0 < r)
    (h : HasModulusCharacterBounds r (t+100) 6500 (reportL (t+100) : ℝ)) :
    naturalTerms.Holds (ComparatorHarmonicProgressions.harmonicProgressionGap
      (Syn.shift comparatorWeightPrecision) (Syn.shift (cutoffTm (var 0))) (var 0)
      (Syn.shift (comparatorHarmonicAllowance (var 0)))) (Fin.cases r ![t,d]) := by
  let e₂ : Fin 2 → ℕ := ![t,d]
  let e : Fin 3 → ℕ := Fin.cases r e₂
  let y₀ := cutoffTm (var 0 : PTm 2)
  let y := Syn.shift y₀
  let D := Syn.shift comparatorWeightPrecision
  let C := Syn.shift (comparatorHarmonicAllowance (var 0))
  let N := termValue (retainedCount y₀+retainedCount (num 2*y₀)) e₂
  have hv : termValue (var 0) e = r := rfl
  have hy₀ : termValue y₀ e₂ = t+100 := by
    simp only [y₀, cutoffTm, eval_add, eval_numeral, eval_var, e₂, Matrix.cons_val_zero]
  have hy : termValue y e = t+100 := (eval_shift y₀ e₂ r).trans hy₀
  have hd : termValue (degreeTm (var 1)) e₂ = d+1 := by
    simp only [degreeTm, eval_add, eval_numeral, eval_var, e₂, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hD : termValue D e = 2*(d+1)*N+1 := by
    simp only [D, e, eval_shift, comparatorWeightPrecision, eval_succ, eval_add, eval_mul, eval_numeral,
      hd, N, y₀]
  have hCount : termValue (retainedCount y+retainedCount (num 2*y)) e = N := by
    have shift : Syn.shift (retainedCount y₀+retainedCount (num 2*y₀)) =
        retainedCount y+retainedCount (num 2*y) := by
      simp only [y, show ∀ a b : PTm 2, Syn.shift (a+b) = Syn.shift a+Syn.shift b from
        fun _ _ => PTm.subst_add _ _ _, show Syn.shift (num 2*y₀) = num 2*Syn.shift y₀ by
        simp [Syn.shift], shift_retainedCount]
    rw [← shift]
    exact eval_shift _ e₂ r
  have hC : termValue C e = 45500*((t+100).sqrt+1)*(reportL (t+100))^2 := by
    rw [show termValue C e = termValue (comparatorHarmonicAllowance (var 0)) e₂ from
      eval_shift _ _ _]
    change termValue (num 45500*(succ (isqrt y₀)*
      (succ (blog (num 2*y₀))*succ (blog (num 2*y₀))))) e₂ = _
    simp only [eval_isqrt, eval_blog, eval_mul, eval_succ, eval_numeral, hy₀, reportL, pow_two,
      Nat.succ_eq_add_one, Nat.mul_assoc]
  have hN : N ≤ 2*(d+1)*N := by
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right N (show 1 ≤ 2*(d+1) by omega)
  refine holds_harmonicGap_of_logarithmic_bound D y (var 0) C e
    (by omega) (hv.symm ▸ hr)
    (by omega) (by omega) ?_
  rw [hy, hv, hC]
  push_cast
  exact report_logarithmic_budget (t+100) r hr h

/-- Bounded syntax for the two actual harmonic inequalities at one divisor. -/
def harmonicGapSyntax (D y r C : PTm k) : BFm k :=
  let X := num 2*y
  let M := harmonicDyadicMesh X D
  let F := fact (harmonicDyadicHorizon X D)
  let U := harmonicUnit X D
  let A := harmonicWeight M F y r
  let B := harmonicWeight M F X r
  .and (.le B (num 2*A+C*U)) (.le (num 2*A) (B+C*U))

/-- The bounded harmonic check at the report's precision, for all positive
divisors up to the square root of the smaller cutoff. -/
def reportSmallDivisorHarmonicSyntax : BFm 2 :=
  let y := cutoffTm (var 0 : PTm 2)
  let m := degreeTm (var 1 : PTm 2)
  .all (succ (isqrt y))
    (.imp (.and (.lt zero (var 0)) (.eq (rem (Syn.shift m) (var 0)) zero))
      (harmonicGapSyntax (Syn.shift comparatorWeightPrecision) (Syn.shift y) (var 0)
        (Syn.shift (comparatorHarmonicAllowance (var 0)))))

/-- A uniform iPRA proof of the bounded harmonic check supplies the
small-divisor hypothesis of the actual GRH receiver. -/
theorem grh_of_bounded_small_divisor_harmonic
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      formula reportSmallDivisorHarmonicSyntax) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply ComparatorHarmonicSmallDivisors.grh_of_small_divisor_harmonic_gaps
  refine .impI ?_
  let Δ := [largeRange ⋏ sieveLargeRange]
  have b := Prf.impE h.wk (Prf.hyp0 : Δ ⊢[PRAAx] largeRange ⋏ sieveLargeRange)
  have hm := Order.shift_one_le (degree_one_le (Γ := Δ) (var 1))
  refine .allI (.impI (.impI ?_))
  let Y := Syn.shift (cutoffTm (var 0 : PTm 2))
  let m := Syn.shift (degreeTm (var 1 : PTm 2))
  let r : PTm 3 := var 0
  let Γ := le r (isqrt Y) :: dvd r m :: Δ.map Fm.shift
  have hd : Γ ⊢[PRAAx] dvd r m := Prf.hyp1
  have pos := Common.one_le_of_pos (pos_of_dvd (Common.pos_of_one_le hm.wk.wk) hd)
  have idx : Γ ⊢[PRAAx] lt r (Syn.shift (succ (isqrt (cutoffTm (var 0 : PTm 2))))) := by
    have endEq : Syn.shift (succ (isqrt (cutoffTm (var 0 : PTm 2)))) = succ (isqrt Y) := by
      simp [Y, Syn.shift, isqrt]
    rw [endEq]
    exact Order.lt_succ_of_le Prf.hyp0
  exact Prf.impE (Prf.impE b.allOpen.wk.wk idx) (.andI pos hd)

/-- The executable bounded check for the remaining harmonic columns. -/
def reportSmallDivisorHarmonicBit : PTm 2 := bit reportSmallDivisorHarmonicSyntax var

/-- The check accepts exactly the bounded small-divisor harmonic formula. -/
theorem reportSmallDivisorHarmonic_verify {Γ : List (Fm PTm 2)} :
    Γ ⊢[PRAAx] Fm.iff (reportSmallDivisorHarmonicBit ≐ one) (formula reportSmallDivisorHarmonicSyntax) := by
  simpa only [reportSmallDivisorHarmonicBit, Fm.subst_id] using
    bounded_reflection (Γ := Γ) reportSmallDivisorHarmonicSyntax var

/-- It suffices to prove that the explicit harmonic verifier accepts
uniformly above the two elementary cutoffs. -/
theorem grh_of_small_divisor_harmonic_acceptance
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      (reportSmallDivisorHarmonicBit ≐ one)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_bounded_small_divisor_harmonic
    (.impI (reportSmallDivisorHarmonic_verify.iffMp (.impE h.wk Prf.hyp0)))

/-- Only the divisor moduli in the remaining analytic range need character estimates. -/
def HasSmallDivisorCharacterBounds (m n : ℕ) : Prop :=
  ∀ q, 0 < q → q ≤ n.sqrt → q ∣ m → HasModulusCharacterBounds q n 6500 (reportL n : ℝ)

/-- The character estimates at fixed numerals give a closed iPRA proof of
the full bounded small-divisor harmonic check at those numerals. -/
theorem prove_small_divisor_harmonic_at_numerals (d t : ℕ)
    (h : HasSmallDivisorCharacterBounds (d+1) (t+100)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      (formula reportSmallDivisorHarmonicSyntax).subst (fun i => num (![t,d] i)) := by
  apply prove_bounded_at_numerals
  intro r hb hrow
  let e : Fin 3 → ℕ := Fin.cases r ![t,d]
  let m := Syn.shift (degreeTm (var 1 : PTm 2))
  have hr : 0 < r := (holds_lt zero (var 0) e).1 hrow.1
  have hrem : termValue (rem m (var 0)) e = 0 := hrow.2
  have hd : termValue m e = d+1 := by
    simp only [m, e, eval_shift, degreeTm, eval_add, eval_var, eval_numeral,
      Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [eval_rem m (var 0) e (show 0 < termValue (var 0) e from hr), hd, show termValue (var 0) e = r from rfl] at hrem
  have hidx := (holds_lt _ _ e).1 hb
  have hb' : r < (t+100).sqrt+1 := by
    simpa only [e, eval_shift, eval_succ, eval_isqrt, cutoffTm, eval_add, eval_numeral, eval_var,
      Fin.cases_zero, Matrix.cons_val_zero] using hidx
  exact holds_report_harmonicGap_of_characterBounds d t r hr
    (h r hr (Nat.le_of_lt_succ hb') (Nat.dvd_of_mod_eq_zero hrem))

/-- With wider-box nonvanishing at the two report cutoffs, the sharper grid
construction yields the closed bounded harmonic check at fixed numerals. -/
theorem prove_small_divisor_harmonic_at_counted_precision (d t : ℕ) (hmn : d+1 ≤ t+100)
    (hz : ReportWiderBoxesZeroFree (d+1) (t+100)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      (formula reportSmallDivisorHarmonicSyntax).subst (fun i => num (![t,d] i)) :=
  prove_small_divisor_harmonic_at_numerals d t (fun q _ _ hq =>
    hasCharacterBounds_at_counted_precision (d+1) (t+100) (by omega) hmn (by omega) hz q
      (Nat.mem_divisors.mpr ⟨hq, by omega⟩))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComparatorHarmonicLogTransfer
