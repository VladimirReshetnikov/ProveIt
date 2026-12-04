import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticTableReading
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.OrderedDirichletSeries

/-!
# Cofinal complex quartic observations

At positive real part, the ordered Dirichlet prefix converges to the
continued L-function. The checked finite comparison transfers that
limit to a cofinal sequence of actual compiled complex observations.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticTableReading

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic
open QuarticCharacterReading (character character_natCast coefficient residueValue eval_qchP)
open scoped BigOperators
open Filter

/-- The compiled quartic character is nonprincipal. -/
theorem character_ne_principal (m : Nat) (hm : Nat.Prime (4*m+1)) : character m hm ≠ 1 := by
  let M : PTm 1 := var 0
  let A := qchA M
  let e : Fin 1 → Nat := ![m]
  let Γ := [Primes.prime (qchP M)]
  have hp : naturalTerms.Holds (Primes.prime (qchP M)) e := holds_prime_of_prime _ _
    (by simpa only [eval_qchP, eval_var, M, e, Matrix.cons_val_zero] using hm)
  have witness := quart_class1_witness (Prf.hyp0 : Γ ⊢[PRAAx] Primes.prime (qchP M))
  have ltA := (holds_lt _ _ e).1 (naturalTerms_sound witness.andE₁ e (by simpa))
  have c1 := eval_eq_single e hp (quart_class1_one (Prf.hyp0 : Γ ⊢[PRAAx] Primes.prime (qchP M)))
  have total := (holds_le _ _ e).1 (naturalTerms_sound (qch_bound_at (c := A)
    (Prf.hyp0 : Γ ⊢[PRAAx] Primes.prime (qchP M))) e (by simpa))
  simp only [eval_qchP, eval_var, M, e, Matrix.cons_val_zero] at ltA
  simp only [eval_inst2, eval_succ, eval_zero, eval_var, M, e, Matrix.cons_val_zero] at c1
  simp only [eval_add, eval_inst2, eval_succ, eval_zero, eval_var, M, e, Matrix.cons_val_zero] at total
  have c3 : coefficient quartC3 (termValue A e) m = 0 := by
    change coefficient quartC1 (termValue A e) m = 1 at c1
    change coefficient quartC0 (termValue A e) m + coefficient quartC1 (termValue A e) m +
      coefficient quartC2 (termValue A e) m + coefficient quartC3 (termValue A e) m ≤ 1 at total
    omega
  have imA : (character m hm (termValue A e : ZMod (4*m+1))).im = 1 := by
    rw [character_natCast, Nat.mod_eq_of_lt ltA]
    change (coefficient quartC1 (termValue A e) m : ℝ) - coefficient quartC3 (termValue A e) m = 1
    have c1' : coefficient quartC1 (termValue A e) m = 1 := c1
    simp [c1', c3]
  intro h
  rw [h] at imA
  by_cases hu : IsUnit (termValue A e : ZMod (4*m+1))
  · rw [MulChar.one_apply hu, Complex.one_im] at imA
    norm_num at imA
  · rw [MulChar.map_nonunit _ hu, Complex.zero_im] at imA
    norm_num at imA

/-- An actual evaluator real-part margin transfers to the exact finite
Dirichlet sum with the two precision allowances deducted. -/
theorem exactPrefix_re_lower_of_phaseLimits (N K p m a b tpos tneg den : Nat)
    (hm : Nat.Prime (4*m+1)) (hb : 0 < b) (hphase : phaseLimits N tpos tneg den) :
    (standardPrefix N K p m a b tpos tneg den).re -
        ((N : ℝ) / (2 : ℝ)^K + (N : ℝ) / (2 : ℝ)^p) ≤
      (exactPrefix (fun n => character m hm n) N (argument a b tpos tneg den)).re := by
  have h := (Complex.abs_re_le_norm _).trans
    (standardPrefix_error_of_phaseLimits N K p m a b tpos tneg den hm hb hphase)
  rw [Complex.sub_re] at h
  linarith [(abs_le.mp h).1]

/-- The actual complex evaluator tends to the named continued
L-function at every positive rational real part, once the actual phase
observations have their exact exponential limits. -/
theorem cofinalPrefix_tendsto_LFunction_of_phaseLimits (m a b tpos tneg den : Nat)
    (hm : Nat.Prime (4*m+1)) (hb : 0 < b) (ha : 0 < realArgument a b)
    (hphase : ∀ N, phaseLimits N tpos tneg den) :
    Tendsto (fun t => standardPrefix (2^t) (t+t) (t+t) m a b tpos tneg den) atTop
      (nhds ((character m hm).LFunction (argument a b tpos tneg den))) := by
  let χ := character m hm
  let s := argument a b tpos tneg den
  have hs : 0 < s.re := by
    simpa [s, argument, Complex.mul_re] using ha
  have hOrdered := OrderedDirichletSeries.tendsto_LFunction (χ : ZMod (4*m+1) → ℂ) 1
    (χ.sum_eq_zero_of_ne_one (character_ne_principal m hm)) (fun x => χ.norm_le_one x) hs
  have hCut : Tendsto (fun t : Nat => 2^t) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.lt_two_pow_self.le) tendsto_id
  have hExact : Tendsto (fun t => exactPrefix (χ ·) (2^t) s) atTop (nhds (χ.LFunction s)) :=
    hOrdered.comp hCut
  let raw (t : Nat) := standardPrefix (2^t) (t+t) (t+t) m a b tpos tneg den
  have hBound (t : Nat) : ‖exactPrefix (χ ·) (2^t) s - raw t‖ ≤ (2 : ℝ) / (2 : ℝ)^t := by
    have h := standardPrefix_error_of_phaseLimits (2^t) (t+t) (t+t) m a b tpos tneg den hm hb (hphase _)
    refine h.trans_eq ?_
    simp only [Nat.cast_pow, Nat.cast_ofNat, pow_add]
    field_simp
    ring
  have hVanish : Tendsto (fun t : Nat => (2 : ℝ) / (2 : ℝ)^t) atTop (nhds 0) := by
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2 : ℝ)⁻¹ by positivity) (by norm_num)
    simpa [div_eq_mul_inv, inv_pow] using Tendsto.const_mul (2 : ℝ) t
  have hErr : Tendsto (fun t => exactPrefix (χ ·) (2^t) s - raw t) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hBound hVanish)
  simpa only [sub_sub_cancel, sub_zero, raw, s, χ] using hExact.sub hErr

/-- The actual phase observations have the exponential limits required by
the finite decoder at every positive index. -/
theorem phaseLimits_compiled (N tpos tneg den : Nat) (hden : 0 < den) :
    phaseLimits N tpos tneg den := by
  intro n hn _
  simpa only [observedPhase, ComplexPhaseReading.standardSample, exactPhase, imaginaryArgument,
    ComplexPhaseReading.phaseCoefficient] using
    ComplexPhaseReading.standardSample_tendsto_exp n tpos tneg den hn hden

/-- The compiled finite program approximates the actual Dirichlet sum at
the supplied rational complex argument. -/
theorem standardPrefix_error (N K p m a b tpos tneg den : Nat)
    (hm : Nat.Prime (4*m+1)) (hb : 0 < b) (hden : 0 < den) :
    ‖exactPrefix (fun n => character m hm n) N (argument a b tpos tneg den) -
      standardPrefix N K p m a b tpos tneg den‖ ≤ (N : ℝ) / (2 : ℝ)^K + (N : ℝ) / (2 : ℝ)^p :=
  standardPrefix_error_of_phaseLimits N K p m a b tpos tneg den hm hb (phaseLimits_compiled _ _ _ _ hden)

/-- At a positive real part the cofinal compiled observations tend to the
named complex Dirichlet L-function. -/
theorem cofinalPrefix_tendsto_LFunction (m a b tpos tneg den : Nat)
    (hm : Nat.Prime (4*m+1)) (hb : 0 < b) (ha : 0 < realArgument a b) (hden : 0 < den) :
    Tendsto (fun t => standardPrefix (2^t) (t+t) (t+t) m a b tpos tneg den) atTop
      (nhds ((character m hm).LFunction (argument a b tpos tneg den))) :=
  cofinalPrefix_tendsto_LFunction_of_phaseLimits m a b tpos tneg den hm hb ha
    (fun N => phaseLimits_compiled N tpos tneg den hden)

/-- The actual finite evaluator's real part bounds that of the exact
finite Dirichlet sum after subtracting the two precision allowances. -/
theorem exactPrefix_re_lower (N K p m a b tpos tneg den : Nat)
    (hm : Nat.Prime (4*m+1)) (hb : 0 < b) (hden : 0 < den) :
    (standardPrefix N K p m a b tpos tneg den).re -
        ((N : ℝ) / (2 : ℝ)^K + (N : ℝ) / (2 : ℝ)^p) ≤
      (exactPrefix (fun n => character m hm n) N (argument a b tpos tneg den)).re :=
  exactPrefix_re_lower_of_phaseLimits N K p m a b tpos tneg den hm hb (phaseLimits_compiled _ _ _ _ hden)

/-- The total absolute error allowance for the actual finite quartic observation. -/
noncomputable def cutoffAllowance (N K p q : Nat) (B : ℝ) : ℝ :=
  2 * q * B / (N.sqrt : ℝ) + ((N : ℝ) / (2 : ℝ)^K + (N : ℝ) / (2 : ℝ)^p)

/-- The literal finite observation has an explicit error at every positive whole-period cutoff. -/
theorem standardPrefix_LFunction_error (N K p m a b tpos tneg den : Nat) {B : ℝ}
    (hm : Nat.Prime (4*m+1)) (hb : 0 < b) (hden : 0 < den) (hN : 0 < N) (hperiod : 4*m+1 ∣ N)
    (hσ : 1/2 ≤ realArgument a b) (hB : ‖argument a b tpos tneg den‖ ≤ B) :
    ‖(character m hm).LFunction (argument a b tpos tneg den) -
      standardPrefix N K p m a b tpos tneg den‖ ≤ cutoffAllowance N K p (4*m+1) B := by
  letI : NeZero (4*m+1) := ⟨by omega⟩
  let χ := character m hm
  let s := argument a b tpos tneg den
  let approx := standardPrefix N K p m a b tpos tneg den
  let exactSum := exactPrefix (χ ·) N s
  have hσ' : 1/2 ≤ s.re := by
    simpa [s, argument, Complex.mul_re] using hσ
  have htail : ‖χ.LFunction s - exactSum‖ ≤ 2 * (4*m+1 : Nat) * B / (N.sqrt : ℝ) :=
    OrderedDirichletSeries.norm_LFunction_sub_prefix_le_natSqrt (χ : ZMod (4*m+1) → ℂ)
      (χ.sum_eq_zero_of_ne_one (character_ne_principal m hm)) (fun x => χ.norm_le_one x) hσ' hB hN hperiod
  have hround : ‖exactSum - approx‖ ≤ (N : ℝ) / (2 : ℝ)^K + (N : ℝ) / (2 : ℝ)^p :=
    standardPrefix_error N K p m a b tpos tneg den hm hb hden
  calc
    ‖χ.LFunction s - approx‖ = ‖(χ.LFunction s - exactSum) + (exactSum - approx)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ ‖χ.LFunction s - exactSum‖ + ‖exactSum - approx‖ := norm_add_le _ _
    _ ≤ cutoffAllowance N K p (4*m+1) B := add_le_add htail hround

/-- A verified norm margin of the compiled observation transfers to the named L-function. -/
theorem LFunction_margin_of_standardPrefix (N K p m a b tpos tneg den : Nat) {B margin : ℝ}
    (hm : Nat.Prime (4*m+1)) (hb : 0 < b) (hden : 0 < den) (hN : 0 < N) (hperiod : 4*m+1 ∣ N)
    (hσ : 1/2 ≤ realArgument a b) (hB : ‖argument a b tpos tneg den‖ ≤ B)
    (hmargin : margin + cutoffAllowance N K p (4*m+1) B ≤ ‖standardPrefix N K p m a b tpos tneg den‖) :
    margin ≤ ‖(character m hm).LFunction (argument a b tpos tneg den)‖ := by
  have h := norm_sub_norm_le (standardPrefix N K p m a b tpos tneg den)
    ((character m hm).LFunction (argument a b tpos tneg den))
  rw [norm_sub_rev] at h
  have herror := standardPrefix_LFunction_error N K p m a b tpos tneg den hm hb hden hN hperiod hσ hB
  linarith

/-- The dyadic precision clock uses this positive whole-period cutoff. -/
def periodCutoff (q t : Nat) : Nat := q * (2^t)^2

/-- One common dyadic stage gives a uniform numerical error on any bounded part of `Re s ≥ 1/2`. -/
theorem dyadicPrefix_LFunction_error (t m a b tpos tneg den : Nat) {B : ℝ}
    (hm : Nat.Prime (4*m+1)) (hb : 0 < b) (hden : 0 < den)
    (hσ : 1/2 ≤ realArgument a b) (hB : ‖argument a b tpos tneg den‖ ≤ B) :
    ‖(character m hm).LFunction (argument a b tpos tneg den) -
      standardPrefix (periodCutoff (4*m+1) t) (t+t+t) (t+t+t) m a b tpos tneg den‖ ≤
      2 * (4*m+1 : Nat) * (B+1) / (2 : ℝ)^t := by
  let q := 4*m+1
  let N := periodCutoff q t
  have hq : 0 < q := by dsimp [q]; omega
  have hN : 0 < N := by dsimp [N, periodCutoff]; positivity
  have hperiod : q ∣ N := dvd_mul_right _ _
  have hsqrt : (2 : ℝ)^t ≤ (N.sqrt : ℝ) := by
    have hnat : 2^t ≤ N.sqrt := Nat.le_sqrt'.2 <| by
      change (2^t)^2 ≤ q * (2^t)^2
      simpa using Nat.mul_le_mul_right ((2^t)^2) hq
    exact_mod_cast hnat
  have hB0 := (norm_nonneg _).trans hB
  have htail : 2 * (q : ℝ) * B / (N.sqrt : ℝ) ≤ 2 * q * B / (2 : ℝ)^t :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt
  have hprecision : (N : ℝ) / (2 : ℝ)^(t+t+t) = (q : ℝ) / (2 : ℝ)^t := by
    simp only [N, periodCutoff, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, pow_two]
    field_simp
  refine (standardPrefix_LFunction_error N (t+t+t) (t+t+t) m a b tpos tneg den
    hm hb hden hN hperiod hσ hB).trans ?_
  rw [cutoffAllowance, hprecision]
  exact (_root_.add_le_add htail le_rfl).trans_eq (by ring)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticTableReading
