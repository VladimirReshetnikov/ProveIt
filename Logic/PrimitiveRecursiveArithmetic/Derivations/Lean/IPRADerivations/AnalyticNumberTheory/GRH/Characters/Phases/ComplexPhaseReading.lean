import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.HarmonicLogReading
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.ComplexExponentialTaylor
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Standard-model reading of the complex phase sampler
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexPhaseReading

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.ConciseIPRA.Syn (var)
open StandardArithmetic StandardGaussian
open RationalSupMetric (numeratorOf denominatorOf)
open ComplexLogarithmRemainder (code re im)
open GaussianRationalHorner (qadd qmul represents)
open GaussianRationalReciprocal (power qone)
open GaussianRationalPolynomialExponential (inverseFactorial scalarSum)
open GaussianRationalL1 (rawDen rawGaussian raw_represents raw_den_positive)
open Filter
open scoped Fm Topology BigOperators

variable {k l : Nat}

private theorem readInteger_add (x y : ZT k) (e : Fin k → Nat) :
    readInteger (x+y) e = readInteger x e + readInteger y e := by
  change (termValue (x.pos+y.pos) e : ℝ) - termValue (x.neg+y.neg) e = _
  simp only [eval_add, Nat.cast_add, readInteger]
  ring

private theorem readInteger_neg (x : ZT k) (e : Fin k → Nat) :
    readInteger (-x) e = -readInteger x e := by
  change (termValue x.neg e : ℝ) - termValue x.pos e = _
  unfold readInteger
  ring

private theorem readInteger_sub (x y : ZT k) (e : Fin k → Nat) :
    readInteger (x-y) e = readInteger x e - readInteger y e := by
  change readInteger (x + -y) e = _
  rw [readInteger_add, readInteger_neg, sub_eq_add_neg]

private noncomputable def readGaussianInteger (a : PTm k) (e : Fin k → Nat) : ℂ :=
  ⟨readInteger (re a) e, readInteger (im a) e⟩

private theorem readGaussianInteger_code (x y : ZT k) (e : Fin k → Nat) :
    readGaussianInteger (code x y) e = ⟨readInteger x e, readInteger y e⟩ :=
  Complex.ext (read_code x y e).1 (read_code x y e).2

private theorem readGaussianInteger_mul (a b : PTm k) (e : Fin k → Nat) :
    readGaussianInteger (ComplexLogarithmRemainder.mul a b) e =
      readGaussianInteger a e * readGaussianInteger b e := by
  rw [ComplexLogarithmRemainder.mul, readGaussianInteger_code, readInteger_sub, readInteger_add,
    readInteger_mul, readInteger_mul, readInteger_mul, readInteger_mul]
  rfl

private theorem readGaussianInteger_add (a b : PTm k) (e : Fin k → Nat) :
    readGaussianInteger (ComplexLogarithmRemainder.add a b) e =
      readGaussianInteger a e + readGaussianInteger b e := by
  rw [ComplexLogarithmRemainder.add, readGaussianInteger_code, readInteger_add, readInteger_add]
  rfl

private theorem readGaussianInteger_neg (a : PTm k) (e : Fin k → Nat) :
    readGaussianInteger (ComplexLogarithmRemainder.neg a) e = -readGaussianInteger a e := by
  rw [ComplexLogarithmRemainder.neg, readGaussianInteger_code, readInteger_neg, readInteger_neg]
  rfl

private theorem readGaussianInteger_scale (d a : PTm k) (e : Fin k → Nat) :
    readGaussianInteger (ComplexLogarithmRemainder.scale d a) e =
      Complex.ofReal (termValue d e : ℝ) * readGaussianInteger a e := by
  rw [ComplexLogarithmRemainder.scale, readGaussianInteger_code, readInteger_mul, readInteger_mul,
    readInteger_nat]
  exact Complex.ext (by simp [readGaussianInteger, Complex.mul_re]) (by simp [readGaussianInteger, Complex.mul_im])

private theorem read_code_fraction_model (q a D : PTm k) (e : Fin k → Nat)
    (h : naturalTerms.Holds (represents q a D) e) (hD : 0 < termValue D e) :
    readGaussian q e = readGaussianInteger a e / Complex.ofReal (termValue D e : ℝ) := by
  rw [readGaussian_represented_model _ _ _ e h hD]
  exact Complex.ext (by simp [readGaussianInteger]) (by simp [readGaussianInteger])

private theorem read_code_fraction (q a D : PTm k) (e : Fin k → Nat)
    (h : ([] : List (Fm PTm k)) ⊢[PRAAx] represents q a D)
    (hD : ([] : List (Fm PTm k)) ⊢[PRAAx] le one D) :
    readGaussian q e = readGaussianInteger a e / Complex.ofReal (termValue D e : ℝ) :=
  read_code_fraction_model q a D e (naturalTerms_sound h e (by simp))
    ((holds_le _ _ e).1 (naturalTerms_sound hD e (by simp)))

private theorem read_raw (q : PTm k) (e : Fin k → Nat) :
    readGaussian q e = readGaussianInteger (rawGaussian q) e / Complex.ofReal (termValue (rawDen q) e : ℝ) :=
  read_code_fraction _ _ _ e (raw_represents q) (raw_den_positive q)

theorem read_recode (q : PTm k) (e : Fin k → Nat) :
    readGaussian (GaussianFastValueCut.recode q) e = readGaussian q e :=
  (read_code_fraction _ _ _ e (GaussianFastValueCut.recode_represents q) (raw_den_positive q)).trans (read_raw q e).symm

theorem read_qmul (q r : PTm k) (e : Fin k → Nat) :
    readGaussian (qmul q r) e = readGaussian q e * readGaussian r e := by
  have h := GaussianRationalHorner.qmul_represents (Γ := []) q r _ _ _ _ (raw_den_positive q) (raw_den_positive r)
    (raw_represents q) (raw_represents r)
  have hp := GaussianRationalHorner.positive_product (Γ := []) _ _ (raw_den_positive q) (raw_den_positive r)
  rw [read_code_fraction _ _ _ e h hp, readGaussianInteger_mul, eval_mul, Nat.cast_mul,
    Complex.ofReal_mul, read_raw q e, read_raw r e, mul_div_mul_comm]

theorem read_qadd (q r : PTm k) (e : Fin k → Nat) :
    readGaussian (qadd q r) e = readGaussian q e + readGaussian r e := by
  let A := rawDen q
  let B := rawDen r
  have hA : ([] : List (Fm PTm k)) ⊢[PRAAx] le one A := raw_den_positive q
  have hB : ([] : List (Fm PTm k)) ⊢[PRAAx] le one B := raw_den_positive r
  have hp := GaussianRationalHorner.positive_product _ _ hA hB
  have hq := GaussianRationalHorner.represents_rescale (Γ := []) q (rawGaussian q) A B (raw_represents q)
  have hr := GaussianRationalHorner.represents_rescale (Γ := []) r (rawGaussian r) B A (raw_represents r)
  have addRep := GaussianRationalHorner.qadd_represents q r _ _ (A*B) hp hq
    (GaussianRationalHorner.represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _)
      (LeanProofs.IPRA.mul_comm B A) hr)
  rw [read_code_fraction _ _ _ e addRep hp, readGaussianInteger_add, readGaussianInteger_scale,
    readGaussianInteger_scale, eval_mul, Nat.cast_mul, Complex.ofReal_mul, read_raw q e, read_raw r e]
  have hapos : 0 < termValue A e := (holds_le _ _ e).1 (naturalTerms_sound hA e (by simp))
  have hbpos : 0 < termValue B e := (holds_le _ _ e).1 (naturalTerms_sound hB e (by simp))
  have ha : Complex.ofReal (termValue A e : ℝ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by exact_mod_cast hapos.ne')
  have hb : Complex.ofReal (termValue B e : ℝ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by exact_mod_cast hbpos.ne')
  change (_ * _ + _ * _) / (Complex.ofReal (termValue A e : ℝ) * Complex.ofReal (termValue B e : ℝ)) =
    _ / Complex.ofReal (termValue A e : ℝ) + _ / Complex.ofReal (termValue B e : ℝ)
  field_simp

theorem read_inst2 (C : PTm 2) (x y : PTm k) (e : Fin k → Nat) :
    readGaussian (inst2 C x y) e = readGaussian C ![termValue x e, termValue y e] := by
  rw [inst2, readGaussian_subst]
  congr 1
  funext i
  fin_cases i <;> rfl

private noncomputable def readNat (x : Nat) : ℂ := readGaussian (var 0 : PTm 1) ![x]

private theorem readGaussian_term (q : PTm k) (e : Fin k → Nat) :
    readGaussian q e = readNat (termValue q e) := by
  have h := readGaussian_subst (var 0 : PTm 1) ![q] e
  rw [Syn.subst_var, Matrix.cons_val_zero] at h
  rw [h, readNat]
  congr 1
  funext i
  fin_cases i
  rfl

private theorem read_inverseFactorial (j : PTm k) (e : Fin k → Nat) :
    readGaussian (inverseFactorial j) e = (1 : ℂ) / ((termValue j e).factorial : ℂ) := by
  rw [inverseFactorial, ComplexLogarithmRemainder.oneCode,
    read_ofGaussian _ _ _ e (GaussianRationalPolynomialExponential.factorial_positive _),
    readInteger_nat, readInteger_nat, eval_factF, eval_zero, Nat.cast_zero, _root_.zero_div]
  apply Complex.ext <;> simp [one]

theorem read_qone (e : Fin k → Nat) :
    readGaussian (GaussianRationalSyntheticDivision.qone : PTm k) e = 1 := by
  rw [← readGaussian_congr e GaussianRationalPolynomialExponential.inverse_factorial_zero,
    read_inverseFactorial, eval_zero, Nat.factorial_zero, Nat.cast_one, _root_.div_one]

private theorem read_reciprocalOne (e : Fin k → Nat) : readGaussian (qone : PTm k) e = 1 := by
  rw [qone, ComplexLogarithmRemainder.oneCode, read_ofGaussian _ _ _ e (le_refl _),
    readInteger_nat, readInteger_nat, eval_zero, Nat.cast_zero, _root_.zero_div]
  apply Complex.ext <;> simp [one]

private theorem read_power_body (j q : Nat) :
    readGaussian (power (var 1 : PTm 2) (var 0)) ![j,q] = readNat q ^ j := by
  induction j with
  | zero =>
    have h := read_inst2 (power (var 1 : PTm 2) (var 0)) zero (var 1) (![0,q] : Fin 2 → Nat)
    simp only [inst2, GaussianRationalReciprocal.subst_power, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, eval_var, eval_zero] at h
    rw [← h, readGaussian_congr _ (GaussianRationalReciprocal.power_zero _), read_reciprocalOne, pow_zero]
  | succ j ih =>
    have h := read_inst2 (power (var 1 : PTm 2) (var 0)) (succ (var 0)) (var 1) ![j,q]
    simp only [inst2, GaussianRationalReciprocal.subst_power, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, eval_var, eval_succ] at h
    rw [← h, readGaussian_congr _ (GaussianRationalReciprocal.power_succ _ _), read_qmul, ih,
      readGaussian_term (var 1) ![j,q], eval_var, Matrix.cons_val_one, Matrix.cons_val_zero, pow_succ]

theorem read_power (q j : PTm k) (e : Fin k → Nat) :
    readGaussian (power q j) e = readGaussian q e ^ termValue j e := by
  have h := read_inst2 (power (var 1 : PTm 2) (var 0)) j q e
  simp only [inst2, GaussianRationalReciprocal.subst_power, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  rw [h, read_power_body, readGaussian_term q e]

private theorem read_scalarSum_body (j q : Nat) :
    readGaussian (scalarSum (var 1 : PTm 2) (var 0)) ![j,q] =
      ∑ i ∈ Finset.range (j+1), readNat q ^ i / (i.factorial : ℂ) := by
  induction j with
  | zero =>
    have h := read_inst2 (scalarSum (var 1 : PTm 2) (var 0)) zero (var 1) (![0,q] : Fin 2 → Nat)
    simp only [inst2, GaussianRationalPolynomialExponential.subst_scalarSum, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, eval_var, eval_zero] at h
    rw [← h, readGaussian_congr _ (GaussianRationalPolynomialExponential.scalar_sum_zero _), read_qone]
    simp
  | succ j ih =>
    have h := read_inst2 (scalarSum (var 1 : PTm 2) (var 0)) (succ (var 0)) (var 1) ![j,q]
    simp only [inst2, GaussianRationalPolynomialExponential.subst_scalarSum, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, eval_var, eval_succ] at h
    rw [← h, readGaussian_congr _ (GaussianRationalPolynomialExponential.scalar_sum_succ _ _), read_qadd, ih,
      read_qmul, read_inverseFactorial, read_power, readGaussian_term (var 1) ![j,q],
      eval_succ, eval_var, eval_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Finset.sum_range_succ (fun i => readNat q ^ i / (i.factorial : ℂ)) (j+1)]
    congr 1
    rw [one_div, div_eq_mul_inv, _root_.mul_comm]

/-- The original finite Gaussian exponential evaluates to the corresponding complex Taylor sum. -/
theorem read_scalarSum (q j : PTm k) (e : Fin k → Nat) :
    readGaussian (scalarSum q j) e = ∑ i ∈ Finset.range (termValue j e + 1),
      readGaussian q e ^ i / (i.factorial : ℂ) := by
  have h := read_inst2 (scalarSum (var 1 : PTm 2) (var 0)) j q e
  simp only [inst2, GaussianRationalPolynomialExponential.subst_scalarSum, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  rw [h, read_scalarSum_body, readGaussian_term q e]

/-- The literal Gaussian rational exponential cutoff reaches its specified
precision at every valuation where the argument norm is bounded by `B`. -/
theorem read_scalar_cutoff_error (z B p : PTm k) (e : Fin k → Nat)
    (hz : ‖readGaussian z e‖ ≤ termValue B e) :
    ‖Complex.exp (readGaussian z e) -
      readGaussian (scalarSum z (GaussianRationalExponentialTail.lastIndex B p)) e‖ ≤
        (1/2 : ℝ)^(termValue p e+3) := by
  rw [read_scalarSum, ← eval_succ,
    StandardArithmetic.eval_eq e (GaussianRationalExponentialTail.last_successor B p)]
  have hcut : termValue (GaussianRationalExponentialTail.cutoff B p) e =
      2*termValue B e+2*(termValue B e)^2+termValue p e+4 := by
    simp only [GaussianRationalExponentialTail.cutoff, ExponentialTail.Nt, eval_add, eval_mul, eval_succ]
    ring
  rw [hcut]
  exact ComplexExponentialTaylor.norm_exp_sub_taylor_cutoff_le _ _ hz

/-- Moving Taylor cutoffs converge to the exponential of the limiting argument. -/
theorem tendsto_moving_taylor_exp {x : Nat → ℂ} {z : ℂ} {K : Nat → Nat}
    (hx : Tendsto x atTop (nhds z)) (hK : Tendsto K atTop atTop) :
    Tendsto (fun p => ∑ i ∈ Finset.range (K p), x p ^ i / (i.factorial : ℂ)) atTop (nhds (Complex.exp z)) := by
  let R := ‖z‖ + 1
  let B := Metric.closedBall (0 : ℂ) R
  have hterm (i : Nat) (w : ℂ) (hw : w ∈ B) :
      ‖w ^ i / (i.factorial : ℂ)‖ ≤ R ^ i / (i.factorial : ℝ) := by
    have hwR : ‖w‖ ≤ R := by simpa only [B, Metric.mem_closedBall, dist_zero_right] using hw
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hwR _) (by positivity)
  have hunif := tendstoUniformlyOn_tsum_nat (Real.summable_pow_div_factorial R) hterm
  rw [← NormedSpace.exp_eq_tsum_div, ← Complex.exp_eq_exp_ℂ] at hunif
  have hmoving : TendstoUniformlyOn
      (fun p w => ∑ i ∈ Finset.range (K p), w ^ i / (i.factorial : ℂ)) Complex.exp atTop B :=
    fun U hU => hK.eventually (hunif U hU)
  have hzB : B ∈ nhds z := by
    have hz : z ∈ Metric.ball 0 R := by
      simp only [Metric.mem_ball, dist_zero_right, R]
      linarith
    exact mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall
  have hwithin : Tendsto x atTop (nhdsWithin z B) := by
    rw [nhdsWithin, tendsto_inf]
    exact ⟨hx, tendsto_principal.mpr (hx.eventually hzB)⟩
  exact hmoving.tendsto_comp Complex.continuous_exp.continuousAt.continuousWithinAt hwithin

/-- The exact Gaussian value of the phase's signed rational constant. -/
noncomputable def phaseCoefficient (tpos tneg den : Nat) : ℂ :=
  -Complex.I * Complex.ofReal (((tpos : ℝ) - (tneg : ℝ)) / (den : ℝ))

/-- Read the original coded multiplier as `-i` times the signed rational exponent. -/
theorem read_coefficient (tpos tneg den : PTm k) (e : Fin k → Nat) (hden : 0 < termValue den e) :
    readGaussian (ComplexPhase.coefficient tpos tneg den) e =
      phaseCoefficient (termValue tpos e) (termValue tneg e) (termValue den e) := by
  have rule : ([] : List (Fm PTm k)) ⊢[PRAAx] le one den ⟶
      represents (ComplexPhase.coefficient tpos tneg den)
        (ComplexLogarithmRemainder.neg (ComplexPhase.numerator tpos tneg)) den :=
    .impI (ComplexPhase.coefficient_represents tpos tneg den Prf.hyp0)
  have h := naturalTerms_sound rule e (by simp) ((holds_le _ _ e).2 hden)
  rw [read_code_fraction_model _ _ _ e h hden, readGaussianInteger_neg, ComplexPhase.numerator,
    readGaussianInteger_code, readInteger_nat, eval_zero, Nat.cast_zero, readInteger, phaseCoefficient]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, neg_div]

/-- The precision of the actual logarithm observation used in one phase sample. -/
def logQueryPrecision (p N tpos tneg den : PTm k) : PTm k :=
  ComplexPhase.logClock (GaussianRadiusExponentialName.inputPrecision
    (ComplexPhase.radius N tpos tneg den) p) N tpos tneg den

/-- The number of Taylor terms used by the actual sample. -/
def sampleCutoff (p N tpos tneg den : PTm k) : PTm k :=
  succ (GaussianRadiusExponentialName.index (ComplexPhase.radius N tpos tneg den) p)

/-- Read the exact phase sample as a moving Taylor prefix at the actual log observation. -/
theorem read_sample (p N tpos tneg den : PTm k) (e : Fin k → Nat) (hden : 0 < termValue den e) :
    let z := readGaussian (ComplexPhase.logSample (logQueryPrecision p N tpos tneg den) N) e *
      phaseCoefficient (termValue tpos e) (termValue tneg e) (termValue den e)
    readGaussian (ComplexPhase.sample p N tpos tneg den) e =
      ∑ i ∈ Finset.range (termValue (sampleCutoff p N tpos tneg den) e), z ^ i / (i.factorial : ℂ) := by
  rw [readGaussian_congr e (ComplexPhase.sample_finite p N tpos tneg den), read_scalarSum,
    read_recode, read_qmul, read_coefficient _ _ _ _ hden, sampleCutoff, eval_succ, logQueryPrecision]

private theorem logQueryPrecision_ge (p N tpos tneg den : PTm k) (e : Fin k → Nat) :
    termValue p e ≤ termValue (logQueryPrecision p N tpos tneg den) e := by
  simp only [logQueryPrecision, ComplexPhase.logClock, GaussianFastValueCut.exponent,
    GaussianRadiusExponentialName.inputPrecision, eval_add]
  omega

private theorem sampleCutoff_ge (p N tpos tneg den : PTm k) (e : Fin k → Nat) :
    termValue p e ≤ termValue (sampleCutoff p N tpos tneg den) e := by
  rw [sampleCutoff, GaussianRadiusExponentialName.index,
    StandardArithmetic.eval_eq e (GaussianRationalExponentialTail.last_successor _ _),
    GaussianRationalExponentialTail.cutoff, ExponentialTail.Nt]
  simp only [eval_add, eval_succ]
  omega

/-- The standard Gaussian values of the literal phase sampler. -/
noncomputable def standardSample (p N tpos tneg den : Nat) : ℂ :=
  readGaussian (ComplexPhase.sample (var 0 : PTm 5) (var 1) (var 2) (var 3) (var 4)) ![p,N,tpos,tneg,den]

/-- The original primitive-recursive sampler converges to `exp (-i t log N)` in the standard model. -/
theorem standardSample_tendsto_exp (N tpos tneg den : Nat) (hN : 0 < N) (hden : 0 < den) :
    Tendsto (fun p => standardSample p N tpos tneg den) atTop
      (nhds (Complex.exp (phaseCoefficient tpos tneg den * Complex.ofReal (Real.log N)))) := by
  let P : PTm 5 := var 0
  let X : PTm 5 := var 1
  let A : PTm 5 := var 2
  let B : PTm 5 := var 3
  let D : PTm 5 := var 4
  let e (p : Nat) : Fin 5 → Nat := ![p,N,tpos,tneg,den]
  let l (p : Nat) := termValue (logQueryPrecision P X A B D) (e p)
  let K (p : Nat) := termValue (sampleCutoff P X A B D) (e p)
  have hl : Tendsto l atTop atTop :=
    tendsto_atTop_mono (fun p => show p ≤ l p from logQueryPrecision_ge P X A B D (e p)) tendsto_id
  have hK : Tendsto K atTop atTop :=
    tendsto_atTop_mono (fun p => show p ≤ K p from sampleCutoff_ge P X A B D (e p)) tendsto_id
  let L (p : Nat) := readGaussian (ComplexPhase.logSample (logQueryPrecision P X A B D) X) (e p)
  have hL : Tendsto L atTop (nhds (Complex.ofReal (Real.log N))) := by
    refine ((HarmonicLogReading.logSample_tendsto_log N hN).comp hl).congr (fun p => ?_)
    have h := read_inst2 (ComplexPhase.logSample (var 0 : PTm 2) (var 1)) (logQueryPrecision P X A B D) X (e p)
    simpa only [inst2, ComplexPhase.subst_logSample, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Function.comp_apply, eval_var, P, X, e, l, L] using h.symm
  rw [_root_.mul_comm (phaseCoefficient tpos tneg den)]
  have h := tendsto_moving_taylor_exp (hL.mul (tendsto_const_nhds (x := phaseCoefficient tpos tneg den))) hK
  refine h.congr (fun p => ?_)
  exact (read_sample P X A B D (e p) (show 0 < termValue D (e p) from hden)).symm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexPhaseReading
