import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticRightBoxGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.HarmonicLogReading
import IPRADerivations.Analysis.Exponential.Estimates.GaussianRationalExponentialTail

/-!
# One local Euler observation on the rational report grid

The actual exponent digit supplies the character observation at the
residue of (N). The harmonic logarithm and the finite Gaussian
exponential supply the observation of (N^{-z}).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LocalEulerObservation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardArithmetic (eval_add eval_mul eval_rem eval_succ eval_zero eval_eq_single holds_lt)
open StandardGaussianFiniteFolds (eval_numeral read_eq_of_value_eq)
open StandardGaussian (readGaussian readGaussian_congr readRational readRational_congr readInteger)
open ComplexPhaseReading (read_qmul read_scalar_cutoff_error)
open RationalIntegerNormalization (normalize)
open QuadraticRightBoxGrid (read_normalize)
open PrincipalRightBoxGrid (vertex)
open NonprincipalExponentCoefficient (valueRow valueTable valueTable_entry TableMatches read_valueTable_error)
open GaussianRationalHorner (qmul qmul_canonical canonical)
open GaussianRationalPolynomialExponential (scalarSum scalarBody)
open GaussianRationalExponentialTail (lastIndex)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The negative of the actual, uncentered rational grid vertex. -/
def negativeVertex (S H i j : PTm n) : PTm n :=
  pairT (normalize (⟨zero,i⟩ : ZT n) S) (normalize (⟨S*H,j⟩ : ZT n) S)

/-- Radius (H+4) for the report vertex. -/
def vertexRadius (H : PTm n) : PTm n := H+num 4

/-- The natural precision of the logarithm sample, with a budget for multiplying by the vertex. -/
def logPrecision (s H : PTm n) : PTm n := s + vertexRadius H + two

/-- The exact finite exponential program evaluated at the sampled negative exponent. -/
def exponential (N s S H i j : PTm n) : PTm n :=
  scalarSum (qmul (negativeVertex S H i j) (ComplexPhase.logSample (logPrecision s H) N))
    (lastIndex (N*vertexRadius H) s)

/-- The Gaussian rational observation of one character-weighted Euler term. -/
def sample (C q h s N S H i j : PTm n) : PTm n :=
  qmul (valueRow C h (s+two) (rem N q)) (exponential N s S H i j)

ipra_subst negativeVertex [RationalIntegerNormalization.subst_normalize,ZT.subst]
ipra_subst vertexRadius
ipra_subst logPrecision
ipra_subst exponential [GaussianRationalPolynomialExponential.subst_scalarSum,ComplexPhase.subst_logSample,
  GaussianRationalExponentialTail.subst_lastIndex]
ipra_subst sample [NonprincipalExponentCoefficient.subst_valueRow]

/-- The explicit primitive-recursive symbol for the local Euler sample. -/
def sampleF : PR 9 := PTm.toPR
  (sample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)

/-- Object readback of the compiled output at arbitrary object arguments. -/
theorem sample_at (C q h s N S H i j : PTm n) :
    Γ ⊢[PRAAx] ConciseIPRA.PTm.app sampleF ![C,q,h,s,N,S,H,i,j] ≐
      qmul (valueRow C h (s+two) (rem N q)) (exponential N s S H i j) := by
  unfold sampleF
  refine (toPR_eq (Γ := Γ)
    (sample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    ![C,q,h,s,N,S,H,i,j]).eqTrans ?_
  rw [subst_sample]
  exact .eqRefl _

/-- The compiled observation is a canonical Gaussian rational. -/
theorem sample_canonical (C q h s N S H i j : PTm n) :
    Γ ⊢[PRAAx] canonical (sample C q h s N S H i j) :=
  qmul_canonical _ _

theorem read_negativeVertex (S H i j : PTm n) (e : Fin n → ℕ) (hS : 0 < termValue S e) :
    readGaussian (negativeVertex S H i j) e =
      -vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e) := by
  have hSn : (termValue S e : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  apply Complex.ext
  · change readRational (fstT (negativeVertex S H i j)) e = _
    rw [negativeVertex,readRational_congr e (fst_pair _ _),read_normalize _ _ e hS]
    simp only [readInteger,eval_zero,Complex.neg_re,vertex,Nat.cast_zero,_root_.zero_sub,_root_.neg_div]
  · change readRational (sndT (negativeVertex S H i j)) e = _
    rw [negativeVertex,readRational_congr e (snd_pair _ _),read_normalize _ _ e hS]
    simp only [readInteger,eval_mul,Nat.cast_mul,Complex.neg_im,vertex]
    rw [sub_div,mul_div_cancel_left₀ _ hSn]
    ring

private theorem vertex_bounds {S H i j : ℕ} (hS : 0 < S) (hi : i ≤ 4*S) (hj : j ≤ 2*H*S) :
    0 ≤ (vertex S H i j).re ∧ ‖vertex S H i j‖ ≤ (H : ℝ)+4 := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hi' : (i : ℝ) ≤ 4*(S : ℝ) := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ 2*(H : ℝ)*(S : ℝ) := by exact_mod_cast hj
  have hre : 0 ≤ (i : ℝ)/S := by positivity
  have hre' : (i : ℝ)/S ≤ 4 := (div_le_iff₀ hSr).2 hi'
  have him : (j : ℝ)/S ≤ 2*(H : ℝ) := (div_le_iff₀ hSr).2 hj'
  have him' : 0 ≤ (j : ℝ)/S := by positivity
  refine ⟨hre,(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  change |(i : ℝ)/S|+|(j : ℝ)/S-H| ≤ (H : ℝ)+4
  rw [abs_of_nonneg hre]
  have habs : |(j : ℝ)/S-H| ≤ H := abs_le.2 ⟨by linarith only [him'],by linarith only [him]⟩
  linarith only [hre',habs]

private theorem valueRow_index_congr (C h s I I' : PTm n) (e : Fin n → ℕ) (he : termValue I e = termValue I' e) :
    readGaussian (valueRow C h s I) e = readGaussian (valueRow C h s I') e := by
  have hEq : [I ≐ I'] ⊢[PRAAx] valueRow C h s I ≐ valueRow C h s I' := by
    ipra_congr (valueRow (var 0) (var 1) (var 2) (var 3) : PTm 4) with
      [.eqRefl C,.eqRefl h,.eqRefl s,Prf.hyp0]
  exact read_eq_of_value_eq e (eval_eq_single (A := I ≐ I') e he hEq)

/-- Read the actual table observation at the residue of the positive modulus. -/
theorem read_character_error (C q h s N : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hh : 0 < termValue h e)
    (χ : DirichletCharacter ℂ (termValue q e)) (hc : TableMatches C q h e χ) :
    ‖readGaussian (valueRow C h s (rem N q)) e-χ (termValue N e : ℕ)‖ ≤ (1/2 : ℝ)^termValue s e := by
  let r := termValue N e % termValue q e
  let I : PTm n := num r
  have hr : r < termValue q e := Nat.mod_lt _ hq
  have hIndex : naturalTerms.Holds (lt I q) e := (holds_lt I q e).2 (by simpa only [I,eval_numeral] using hr)
  have hp := read_eq_of_value_eq e (eval_eq_single e hIndex
    (valueTable_entry (Γ := [lt I q]) C q h s I Prf.hyp0))
  have hri : termValue (rem N q) e = termValue I e := by simp only [eval_rem _ _ _ hq,I,eval_numeral,r]
  rw [valueRow_index_congr C h s _ _ e hri,← hp]
  have hv := read_valueTable_error C q h s e χ hh hc r hr
  have hχ : χ (r : ℕ) = χ (termValue N e : ℕ) := by
    change χ ((termValue N e % termValue q e : ℕ) : ZMod (termValue q e)) = _
    rw [ZMod.natCast_mod]
  rwa [hχ] at hv

private theorem value_le_pow_two (t : ℕ) : (t : ℝ) ≤ (2 : ℝ)^t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [Nat.cast_succ,pow_succ]
    have ht : (1 : ℝ) ≤ (2 : ℝ)^t := one_le_pow₀ (by norm_num)
    linarith only [ih,ht]

/-- The exponent sent to the finite Gaussian exponential is within
(2^{-s-4}) of (-zlog N), and has radius at most (N(H+4)). -/
theorem exponent_bounds (N s S H i j : PTm n) (e : Fin n → ℕ)
    (hN : 0 < termValue N e) (hS : 0 < termValue S e)
    (hi : termValue i e ≤ 4*termValue S e) (hj : termValue j e ≤ 2*termValue H e*termValue S e) :
    let z := vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e)
    let v := readGaussian (qmul (negativeVertex S H i j) (ComplexPhase.logSample (logPrecision s H) N)) e
    ‖v - -z*(Real.log (termValue N e) : ℂ)‖ ≤ (1/2 : ℝ)^(termValue s e+4) ∧
      ‖v‖ ≤ ((termValue N e)*(termValue H e+4) : ℕ) := by
  let z := vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e)
  let R := termValue H e+4
  let A := ComplexPhase.logSample (logPrecision s H) N
  let w := readGaussian A e
  let ℓ : ℝ := Real.log (termValue N e)
  let p := termValue s e
  have hR : (R : ℝ) = (termValue H e : ℝ)+4 := by simp [R]
  have hZ : ‖z‖ ≤ R := by rw [hR]; exact (vertex_bounds hS hi hj).2
  have hClock : termValue (logPrecision s H) e = p+R+2 := by
    simp only [logPrecision,vertexRadius,eval_add,eval_numeral,p,R,StandardArithmetic.eval_two]
  have hb := HarmonicLogReading.read_logSample_bounds (logPrecision s H) N e hN
  change 0 ≤ w.re ∧ w.re ≤ ℓ ∧ ‖w-(ℓ : ℂ)‖ ≤ 1/(4*(2 : ℝ)^termValue (logPrecision s H) e) at hb
  have hwim : w.im = 0 := by
    simp only [w,A,HarmonicLogReading.read_logSample _ _ _ hN,Complex.ofReal_im]
  have hŵ : ‖w‖ ≤ (termValue N e : ℝ) := by
    have hw : ((w.re : ℝ) : ℂ) = w := Complex.ext rfl hwim.symm
    rw [← hw,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb.1]
    exact hb.2.1.trans ((Real.log_le_sub_one_of_pos (by exact_mod_cast hN)).trans (by linarith))
  rw [read_qmul,read_negativeVertex _ _ _ _ _ hS]
  change ‖-z*w - -z*(ℓ : ℂ)‖ ≤ _ ∧ ‖-z*w‖ ≤ _
  refine ⟨?_,?_⟩
  · rw [← mul_sub,norm_mul,norm_neg]
    rw [hClock] at hb
    calc
      _ ≤ (R : ℝ)*(1/(4*(2 : ℝ)^(p+R+2))) := mul_le_mul hZ hb.2.2 (norm_nonneg _) (by positivity)
      _ ≤ (2 : ℝ)^R*(1/(4*(2 : ℝ)^(p+R+2))) :=
        mul_le_mul_of_nonneg_right (value_le_pow_two R) (by positivity)
      _ = (1/2 : ℝ)^(p+4) := by
        rw [pow_add _ (p+R) 2,pow_add _ p R,pow_add _ p 4,div_pow,one_pow]
        norm_num
        field_simp
        ring
  · rw [norm_mul,norm_neg,Nat.cast_mul]
    exact (mul_le_mul hZ hŵ (norm_nonneg _) (by positivity)).trans_eq (_root_.mul_comm _ _)

private theorem norm_exp_negative_log_le_one {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Complex.exp (-z*(Real.log N : ℂ))‖ ≤ 1 := by
  have hl : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  rw [Complex.norm_exp,← Real.exp_zero]
  refine Real.exp_le_exp.mpr ?_
  have hRe : (-z*(Real.log (N : ℝ) : ℂ)).re = -z.re * Real.log (N : ℝ) := by
    rw [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [hRe]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hl

private theorem exp_stability (x y : ℂ) (hxy : ‖x-y‖ ≤ 1) (hy : ‖Complex.exp y‖ ≤ 1) :
    ‖Complex.exp x-Complex.exp y‖ ≤ 2*‖x-y‖ := by
  have he : (Complex.exp (x-y)-1)*Complex.exp y = Complex.exp x-Complex.exp y := by
    rw [_root_.sub_mul,_root_.one_mul,← Complex.exp_add,sub_add_cancel]
  rw [← he,norm_mul]
  exact (mul_le_mul (Complex.norm_exp_sub_one_le hxy) hy (norm_nonneg _) (by positivity)).trans_eq
    (_root_.mul_one _)

private theorem exponent_eq_cpow {N : ℕ} (hN : 0 < N) (z : ℂ) :
    (N : ℂ)^(-z) = Complex.exp (-z*(Real.log N : ℂ)) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Complex.cpow_def_of_ne_zero hN',← Complex.ofReal_natCast,
    ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ N),_root_.mul_comm]

/-- The exact finite exponential output is within one quarter of the requested
error budget for the local term. -/
theorem read_exponential_error (N s S H i j : PTm n) (e : Fin n → ℕ)
    (hN : 0 < termValue N e) (hS : 0 < termValue S e)
    (hi : termValue i e ≤ 4*termValue S e) (hj : termValue j e ≤ 2*termValue H e*termValue S e) :
    let z := vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e)
    ‖readGaussian (exponential N s S H i j) e-(termValue N e : ℂ)^(-z)‖ ≤
      (1/2 : ℝ)^(termValue s e+2) := by
  let z := vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e)
  let y := -z*(Real.log (termValue N e) : ℂ)
  let p := termValue s e
  let v := readGaussian (qmul (negativeVertex S H i j) (ComplexPhase.logSample (logPrecision s H) N)) e
  have hb := exponent_bounds N s S H i j e hN hS hi hj
  have hn : ‖v-y‖ ≤ (1/2 : ℝ)^(p+4) := hb.1
  have hu : ‖Complex.exp y‖ ≤ 1 := norm_exp_negative_log_le_one hN (vertex_bounds hS hi hj).1
  have hOne : (1/2 : ℝ)^(p+4) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hExp := (exp_stability v y (hn.trans hOne) hu).trans
    (mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 2))
  have hBound : ‖v‖ ≤ termValue (N*vertexRadius H) e := by
    simpa only [vertexRadius,eval_mul,eval_add,eval_numeral] using hb.2
  have hCut : ‖readGaussian (exponential N s S H i j) e-Complex.exp v‖ ≤ (1/2 : ℝ)^(p+3) := by
    have h := read_scalar_cutoff_error _ (N*vertexRadius H) s e hBound
    rw [norm_sub_rev] at h
    exact h
  change ‖readGaussian (exponential N s S H i j) e-(termValue N e : ℂ)^(-z)‖ ≤ _
  rw [exponent_eq_cpow hN]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp v) _).trans ?_
  refine (_root_.add_le_add hCut hExp).trans_eq ?_
  rw [pow_add _ p 3,pow_add _ p 4,pow_add _ p 2]
  norm_num
  ring

/-- Standard-model error for the exact local Euler sample on the rational report grid. -/
theorem sample_error (C q h s N S H i j : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hh : 0 < termValue h e)
    (hN : 0 < termValue N e) (hS : 0 < termValue S e)
    (hi : termValue i e ≤ 4*termValue S e) (hj : termValue j e ≤ 2*termValue H e*termValue S e)
    (χ : DirichletCharacter ℂ (termValue q e)) (hc : TableMatches C q h e χ) :
    let z := vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e)
    ‖readGaussian (sample C q h s N S H i j) e-χ (termValue N e : ℕ)*(termValue N e : ℂ)^(-z)‖ ≤
      (1/2 : ℝ)^termValue s e := by
  let z := vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e)
  let A := readGaussian (valueRow C h (s+two) (rem N q)) e
  let B := readGaussian (exponential N s S H i j) e
  let W := χ (termValue N e : ℕ)
  let E := (termValue N e : ℂ)^(-z)
  let p := termValue s e
  have hA : ‖A-W‖ ≤ (1/2 : ℝ)^(p+2) := by
    have hs : termValue (s+two) e = p+2 := eval_add _ _ _
    have he := read_character_error C q h (s+two) N e hq hh χ hc
    rw [hs] at he
    exact he
  have hB : ‖B-E‖ ≤ (1/2 : ℝ)^(p+2) := read_exponential_error N s S H i j e hN hS hi hj
  have hE : ‖E‖ ≤ 1 := (congrArg norm (exponent_eq_cpow hN z)).le.trans
    (norm_exp_negative_log_le_one hN (vertex_bounds hS hi hj).1)
  have hW : ‖W‖ ≤ 1 := χ.norm_le_one _
  have hP : (1/2 : ℝ)^(p+2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hA' : ‖A‖ ≤ 2 := by
    calc
      ‖A‖ = ‖(A-W)+W‖ := by rw [sub_add_cancel]
      _ ≤ ‖A-W‖+‖W‖ := norm_add_le _ _
      _ ≤ 2 := by linarith only [hA,hP,hW]
  rw [sample,read_qmul]
  change ‖A*B-W*E‖ ≤ (1/2 : ℝ)^p
  calc
    _ = ‖A*(B-E)+(A-W)*E‖ := by congr 1; ring
    _ ≤ ‖A‖*‖B-E‖+‖A-W‖*‖E‖ := by simpa only [norm_mul] using norm_add_le (A*(B-E)) ((A-W)*E)
    _ ≤ 2*(1/2 : ℝ)^(p+2)+(1/2 : ℝ)^(p+2)*1 := _root_.add_le_add
      (mul_le_mul hA' hB (norm_nonneg _) (by norm_num))
      (mul_le_mul hA hE (norm_nonneg _) (by positivity))
    _ ≤ (1/2 : ℝ)^p := by
      rw [pow_add _ p 2]
      norm_num
      nlinarith only [show 0 ≤ (1/2 : ℝ)^p by positivity]

/-- The same error theorem for the primitive-recursive row entry point. -/
theorem sampleF_error (C q h s N S H i j : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hh : 0 < termValue h e)
    (hN : 0 < termValue N e) (hS : 0 < termValue S e)
    (hi : termValue i e ≤ 4*termValue S e) (hj : termValue j e ≤ 2*termValue H e*termValue S e)
    (χ : DirichletCharacter ℂ (termValue q e)) (hc : TableMatches C q h e χ) :
    let z := vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e)
    ‖readGaussian (ConciseIPRA.PTm.app sampleF ![C,q,h,s,N,S,H,i,j]) e-
      χ (termValue N e : ℕ)*(termValue N e : ℂ)^(-z)‖ ≤ (1/2 : ℝ)^termValue s e := by
  rw [readGaussian_congr e (sample_at C q h s N S H i j)]
  exact sample_error C q h s N S H i j e hq hh hN hS hi hj χ hc

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LocalEulerObservation
