import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussian
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# The actual logarithm in the complex phase sampler

The factorial-cleared harmonic mesh reads as `H_(NQ) - H_Q` at mesh
`Q = 4 · 2^p`. Thus the precise logarithm observations used by the phase
sampler converge to the standard logarithm of the original integer.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HarmonicLogReading

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.ConciseIPRA.Syn (var)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open StandardArithmetic StandardGaussian
open Products (fact)
open RationalSupMetric (denominatorOf numeratorOf)
open ComplexLogarithmRemainder (code re im)
open Filter Topology
open scoped Fm BigOperators

variable {k : Nat}

private theorem eval_fact (x : PTm k) (e : Fin k → Nat) :
    termValue (fact x) e = (termValue x e).factorial :=
  eval_factF x zero e

/-- Evaluate the exact integer harmonic sum at any valuation. -/
theorem eval_harmonic_sum (N F : PTm k) (e : Fin k → Nat) :
    termValue (S N F) e = ∑ i ∈ Finset.range (termValue N e), termValue F e / (i+1) := by
  rw [eval_sumF]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hp : 0 < termValue (succ (var 0 : PTm 2)) ![i,termValue F e] := by
    change 0 < i+1
    omega
  simpa only [hB, eval_var, eval_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] using eval_quo (var 1 : PTm 2) (succ (var 0)) ![i,termValue F e] hp

/-- Below its factorial horizon, the integer sum is the exact scaled harmonic sum. -/
theorem read_scaled_harmonic (N L : PTm k) (e : Fin k → Nat)
    (h : termValue N e ≤ termValue L e) :
    (termValue (S N (fact L)) e : ℝ) = ((termValue L e).factorial : ℝ) * (harmonic (termValue N e) : ℝ) := by
  rw [eval_harmonic_sum, eval_fact, Nat.cast_sum, harmonic, Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hle : i + 1 ≤ termValue L e := (Nat.succ_le_of_lt (Finset.mem_range.mp hi)).trans h
  have hdiv := Nat.dvd_factorial (Nat.succ_pos i) hle
  rw [Nat.cast_div hdiv (by positivity : ((i+1 : Nat) : ℝ) ≠ 0)]
  simp only [Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv]

/-- The original normalized factorial-mesh rational is exactly the harmonic difference. -/
theorem read_harmonicLog (N Q : PTm k) (e : Fin k → Nat)
    (hN : 0 < termValue N e) :
    readRational (GammaMeshRobinLogBridge.harmonicLog N Q) e =
      (harmonic (termValue Q e * termValue N e) : ℝ) - (harmonic (termValue Q e) : ℝ) := by
  let F := fact (Q*N)
  have hp : 0 < termValue F e := by
    dsimp only [F]
    rw [eval_fact]
    exact Nat.factorial_pos _
  have hrep := RationalIntegerNormalization.normalize_preserves_value
    (Γ := ([] : List (Fm PTm k))) (GammaMeshRobinLogBridge.harmonicNumerator N Q) F
    (GammaEulerMesh.factorial_positive _)
  have h := read_represented _ _ _ e hrep hp
  have hle : termValue Q e ≤ termValue (Q*N) e := by
    rw [eval_mul]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (termValue Q e) (Nat.succ_le_of_lt hN)
  change readRational (GammaMeshRobinLogBridge.harmonicLog N Q) e = _ at h
  simp only [GammaMeshRobinLogBridge.harmonicNumerator, readInteger, F] at h
  rw [h, read_scaled_harmonic (Q*N) (Q*N) e le_rfl, read_scaled_harmonic Q (Q*N) e hle,
    eval_fact, ← mul_sub, mul_div_cancel_left₀ _ (by positivity), eval_mul]

private theorem read_embed (q : PTm k) (e : Fin k → Nat) :
    readGaussian (RationalGaussianEmbedding.embed q) e = (readRational q e : ℂ) := by
  have hp : 0 < termValue (denominatorOf q) e := by rw [denominatorOf, eval_succ]; omega
  have rep := RationalGaussianEmbedding.embed_represents (Γ := ([] : List (Fm PTm k))) q
  rw [readGaussian_represented _ _ _ e rep hp, RationalGaussianEmbedding.native,
    (read_code _ _ e).1, (read_code _ _ e).2, readInteger_nat, eval_zero, Nat.cast_zero, _root_.zero_div]
  rfl

private theorem eval_mesh (p : PTm k) (e : Fin k → Nat) :
    termValue (GammaEulerConstantName.mesh p) e = 4 * 2^(termValue p e) := by
  rw [GammaEulerConstantName.mesh, GammaEulerConstantName.unit, eval_mul, eval_pw, eval_two]
  rfl

/-- The literal log observation used by the phase compiler has zero imaginary coordinate. -/
theorem read_logSample (p N : PTm k) (e : Fin k → Nat) (hN : 0 < termValue N e) :
    let Q := 4 * 2^(termValue p e)
    readGaussian (ComplexPhase.logSample p N) e =
      Complex.ofReal ((harmonic (Q * termValue N e) : ℝ) - (harmonic Q : ℝ)) := by
  rw [ComplexPhase.logSample, read_embed, read_harmonicLog _ _ e hN, eval_mesh]

/-- A finite harmonic difference underestimates the logarithm by at most one mesh unit. -/
theorem harmonic_gap_log_bounds (N Q : Nat) (hN : 0 < N) (hQ : 0 < Q) :
    let gap := (harmonic (Q * N) : ℝ) - harmonic Q
    0 ≤ gap ∧ gap ≤ Real.log N ∧ Real.log N - gap ≤ 1/(Q : ℝ) := by
  have hQN : 0 < Q*N := Nat.mul_pos hQ hN
  have hle : Q ≤ Q*N := by simpa using Nat.mul_le_mul_left Q (Nat.succ_le_of_lt hN)
  have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hqn : (0 : ℝ) < ↑(Q*N) := by exact_mod_cast hQN
  have hlog : Real.log (↑(Q*N) : ℝ) = Real.log Q + Real.log N := by
    rw [Nat.cast_mul, Real.log_mul hq.ne' hn.ne']
  have hupper := Real.strictAnti_eulerMascheroniSeq'.antitone hle
  simp only [Real.eulerMascheroniSeq', hQ.ne', hQN.ne', if_false, hlog] at hupper
  have hlower := Real.strictMono_eulerMascheroniSeq.monotone hle
  simp only [Real.eulerMascheroniSeq] at hlower
  have hplus := Real.log_le_log hqn (show (↑(Q*N) : ℝ) ≤ ↑(Q*N)+1 by linarith)
  rw [hlog] at hplus
  have hstep : Real.log ((Q : ℝ)+1) - Real.log Q ≤ 1/(Q : ℝ) := by
    rw [← Real.log_div (by positivity) hq.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    field_simp
    ring
  refine ⟨?_, by linarith only [hupper], by linarith only [hlower,hplus,hstep]⟩
  rw [sub_nonneg]
  exact_mod_cast (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hle) (fun i _ _ => by positivity) :
    harmonic Q ≤ harmonic (Q*N))

/-- Quantitative bounds for the original compiled logarithm sampler. -/
theorem read_logSample_bounds (p N : PTm k) (e : Fin k → Nat) (hN : 0 < termValue N e) :
    let z := readGaussian (ComplexPhase.logSample p N) e
    0 ≤ z.re ∧ z.re ≤ Real.log (termValue N e) ∧
      ‖z - (Real.log (termValue N e) : ℂ)‖ ≤ 1/(4 * (2 : ℝ)^(termValue p e)) := by
  let Q : Nat := 4 * 2^(termValue p e)
  have hQ : 0 < Q := by unfold Q; positivity
  have h := harmonic_gap_log_bounds (termValue N e) Q hN hQ
  rw [read_logSample p N e hN]
  simp only [Complex.ofReal_re]
  refine ⟨h.1,h.2.1,?_⟩
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr h.2.1), neg_sub]
  simpa [Q] using h.2.2

/-- The mesh difference `H_(NQ) - H_Q` converges to the natural logarithm of `N`. -/
theorem tendsto_harmonic_gap_log (N : Nat) (hN : 0 < N) :
    Tendsto (fun Q : Nat => (harmonic (Q * N) : ℝ) - harmonic Q) atTop (nhds (Real.log N)) := by
  have hc : Tendsto (fun Q : Nat => Q * N) atTop atTop :=
    tendsto_atTop_mono (fun Q => by simpa using Nat.mul_le_mul_left Q (Nat.succ_le_of_lt hN)) tendsto_id
  have h := ((Real.tendsto_harmonic_sub_log.comp hc).sub Real.tendsto_harmonic_sub_log).add_const (Real.log N)
  rw [sub_self, _root_.zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : Nat)] with Q hQ
  simp only [Function.comp_apply, Nat.cast_mul]
  rw [Real.log_mul (by positivity : (Q : ℝ) ≠ 0) (by positivity : (N : ℝ) ≠ 0)]
  ring

/-- The standard values of the actual phase logarithm observations converge to `log N`. -/
theorem logSample_tendsto_log (N : Nat) (hN : 0 < N) :
    Tendsto (fun p : Nat => readGaussian (ComplexPhase.logSample (var 0 : PTm 2) (var 1)) ![p,N])
      atTop (nhds ((Real.log N : ℝ) : ℂ)) := by
  have hQ : Tendsto (fun p : Nat => 4 * 2^p) atTop atTop :=
    tendsto_atTop_mono (fun p => show p ≤ 4 * 2^p by
      have hp : p ≤ 2^p := Nat.lt_two_pow_self.le
      omega) tendsto_id
  have h := (Complex.continuous_ofReal.tendsto _).comp ((tendsto_harmonic_gap_log N hN).comp hQ)
  refine h.congr (fun p => ?_)
  exact (read_logSample (var 0) (var 1) ![p,N] hN).symm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HarmonicLogReading
