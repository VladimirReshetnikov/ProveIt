import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhaseReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianDistance
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticCharacterReading
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeightReading

/-!
# Standard reading of the finite complex quartic evaluator

The original encoded sum decodes to a product of the compiled character
value, normalized root weight and actual phase sample at each index.
Identification of each phase limit gives a joint analytic error bound
for the resulting finite Dirichlet sum.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticTableReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue term_subst naturalTerms naturalTerms_sound)
open StandardArithmetic
open StandardGaussian
open StandardGaussianDistance (readGaussianInteger read_represented_div distance_sound)
open ComplexLogarithmRemainder (code re im scale)
open ComplexQuarticEvaluator (finiteValue weightedClass summand classCode prefixF data)
open QuarticCharacterReading (character character_natCast coefficient residueValue eval_qchP)
open ComplexPhaseReading (read_qadd read_qmul)
open GaussianCoefficientNameBounds (unit unit_positive)
open scoped BigOperators
open Filter

variable {k : Nat}

/-- The real part supplied by the nonnegative rational exponent. -/
noncomputable def realArgument (a b : Nat) : ℝ := (a : ℝ) / b

/-- The imaginary part supplied by the signed rational exponent. -/
noncomputable def imaginaryArgument (tpos tneg den : Nat) : ℝ := ((tpos : ℝ) - tneg) / den

noncomputable def argument (a b tpos tneg den : Nat) : ℂ :=
  (realArgument a b : ℂ) + (imaginaryArgument tpos tneg den : ℂ) * Complex.I

/-- The phase of the named Dirichlet weight at a positive integer index. -/
noncomputable def exactPhase (n tpos tneg den : Nat) : ℂ :=
  Complex.exp (-Complex.I * (imaginaryArgument tpos tneg den : ℂ) * (Real.log n : ℂ))

/-- The standard interpretation of an actual compiled phase observation. -/
noncomputable def observedPhase (p n tpos tneg den : Nat) : ℂ :=
  readGaussian (ComplexPhase.sample (var 0 : PTm 5) (var 1) (var 2) (var 3) (var 4)) ![p,n,tpos,tneg,den]

/-- The indicated phase limits at the positive indices of the prefix. -/
def phaseLimits (N tpos tneg den : Nat) : Prop :=
  ∀ n, 0 < n → n ≤ N →
    Tendsto (fun p => observedPhase p n tpos tneg den) atTop (nhds (exactPhase n tpos tneg den))

theorem readPhase_terms (p n tpos tneg den : PTm k) (e : Fin k → Nat) :
    readGaussian (ComplexPhase.sample p n tpos tneg den) e =
      observedPhase (termValue p e) (termValue n e) (termValue tpos e) (termValue tneg e) (termValue den e) := by
  have h : Syn.subst ![p,n,tpos,tneg,den]
      (ComplexPhase.sample (var 0 : PTm 5) (var 1) (var 2) (var 3) (var 4)) =
      ComplexPhase.sample p n tpos tneg den := by rw [ComplexPhase.subst_sample]; rfl
  rw [← h, StandardGaussian.readGaussian_subst, observedPhase]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem phase_samples_close {p q n tpos tneg den : Nat} (hn : 0 < n) (hpq : p ≤ q) :
    ‖observedPhase q n tpos tneg den - observedPhase p n tpos tneg den‖ ≤ 1 / (2 : ℝ)^p := by
  let P : PTm 6 := var 0
  let Q : PTm 6 := var 1
  let I : PTm 6 := var 2
  let T : PTm 6 := var 3
  let U : PTm 6 := var 4
  let D : PTm 6 := var 5
  let e : Fin 6 → Nat := ![p,q,n,tpos,tneg,den]
  let Γ := [le P Q, le one I]
  have valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e := by
    intro φ h
    simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact (holds_le P Q e).2 hpq
    · exact (holds_le one I e).2 hn
  have pair := ComplexPhase.later_error P Q I T U D
    (Prf.hyp0.wk : Γ ⊢[PRAAx] le one I) (Prf.hyp0 : Γ ⊢[PRAAx] le P Q)
  have bound := distance_sound e valid (unit_positive P) pair
  rw [readPhase_terms, readPhase_terms, show termValue (one : PTm 6) e = 1 from rfl, Nat.cast_one] at bound
  change ‖observedPhase q n tpos tneg den - observedPhase p n tpos tneg den‖ ≤
      1 / (termValue (unit P) e : ℝ) at bound
  rw [unit, eval_pw, eval_two, Nat.cast_pow, Nat.cast_ofNat] at bound
  exact bound

/-- The object comparison with every later phase sample bounds the distance
to its named standard limit. -/
theorem observedPhase_error {N n tpos tneg den : Nat} (p : Nat) (hn : 0 < n) (hle : n ≤ N)
    (hphase : phaseLimits N tpos tneg den) :
    ‖exactPhase n tpos tneg den - observedPhase p n tpos tneg den‖ ≤ 1 / (2 : ℝ)^p := by
  have h := (continuous_norm.continuousAt.tendsto.comp
    ((hphase n hn hle).sub_const (observedPhase p n tpos tneg den)))
  exact le_of_tendsto h ((eventually_ge_atTop p).mono (fun _ hq => phase_samples_close hn hq))

theorem read_integer_scale (c z : PTm k) (e : Fin k → Nat) :
    readGaussianInteger (scale c z) e = (termValue c e : ℂ) * readGaussianInteger z e := by
  have h := read_code (ZT.ofNat c * re z) (ZT.ofNat c * im z) e
  apply Complex.ext
  · simp only [readGaussianInteger, scale, Complex.mul_re, Complex.natCast_re, Complex.natCast_im]
    have hr := h.1
    rw [readInteger_mul, readInteger_nat] at hr
    linear_combination hr
  · simp only [readGaussianInteger, scale, Complex.mul_im, Complex.natCast_re, Complex.natCast_im]
    have hi := h.2
    rw [readInteger_mul, readInteger_nat] at hi
    linear_combination hi

private theorem read_class (m n : PTm k) (e : Fin k → Nat) (hm : Nat.Prime (4*termValue m e+1)) :
    readGaussianInteger (classCode m n) e = character (termValue m e) hm (termValue n e : ℕ) := by
  let c := rem n (qchP m)
  have hp : 0 < termValue (qchP m) e := by rw [eval_qchP]; positivity
  have read := read_code (⟨inst2 quartC0 c m, inst2 quartC2 c m⟩ : ZT k)
    (⟨inst2 quartC1 c m, inst2 quartC3 c m⟩ : ZT k) e
  rw [character_natCast]
  apply Complex.ext
  · have h := read.1
    simp only [readInteger, eval_inst2, c, eval_rem _ _ _ hp, eval_qchP] at h
    simpa only [readGaussianInteger, classCode, residueValue, readInteger, coefficient] using h
  · have h := read.2
    simp only [readInteger, eval_inst2, c, eval_rem _ _ _ hp, eval_qchP] at h
    simpa only [readGaussianInteger, classCode, residueValue, readInteger, coefficient] using h

/-- Read the original quartic class code without its rational weight or phase. -/
theorem read_classCode (m n : PTm k) (e : Fin k → Nat) (hm : Nat.Prime (4*termValue m e+1)) :
    readGaussianInteger (classCode m n) e = character (termValue m e) hm (termValue n e : ℕ) :=
  read_class m n e hm

theorem eval_weight (K a b n : PTm k) (e : Fin k → Nat) :
    termValue (rootWeight K a b n) e =
      RootWeightReading.weight (termValue K e) (termValue a e) (termValue b e) (termValue n e) := by
  have raw : Syn.subst ![K,a,b,n] (rootWeight (var 0 : PTm 4) (var 1) (var 2) (var 3)) =
      rootWeight K a b n := by rw [subst_rootWeight]; rfl
  rw [← raw, term_subst, RootWeightReading.weight]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The exact real weight used by the Gaussian rational summand. -/
noncomputable def roundedWeight (K a b n : Nat) : ℝ :=
  (RootWeightReading.weight K a b n : ℝ) / (2 : ℝ)^K

theorem read_weightedClass (K m a b n : PTm k) (e : Fin k → Nat) (hm : Nat.Prime (4*termValue m e+1)) :
    readGaussian (weightedClass K m a b n) e =
      character (termValue m e) hm (termValue n e : ℕ) *
        (roundedWeight (termValue K e) (termValue a e) (termValue b e) (termValue n e) : ℂ) := by
  let z := scale (rootWeight K a b n) (classCode m n)
  have h : ([] : List (Fm PTm k)) ⊢[PRAAx] le one (unit K) := unit_positive K
  have hp := (holds_le one (unit K) e).1 (naturalTerms_sound h e (by simp))
  change readGaussian (GaussianRationalHorner.ofGaussian z (unit K)) e = _
  rw [read_represented_div _ z _ e (GaussianRationalHorner.ofGaussian_represents _ _ h) hp]
  rw [show z = scale (rootWeight K a b n) (classCode m n) from rfl, read_integer_scale,
    read_class m n e hm, eval_weight, unit, eval_pw, eval_two]
  push_cast [roundedWeight]
  ring

private theorem eval_num (n : Nat) (e : Fin k → Nat) : termValue (num n) e = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change termValue (succ (num n)) e = n+1
    rw [eval_succ, ih]

/-- The finite sum formed by the literal weight and phase readings. -/
noncomputable def roundedPrefix (f : Nat → ℂ) (N K p a b tpos tneg den : Nat) : ℂ :=
  ∑ i ∈ Finset.range N, f (i+1) * (roundedWeight K a b (i+1) : ℂ) * observedPhase p (i+1) tpos tneg den

private theorem read_finite_num (N : Nat) (K p m a b tpos tneg den : PTm k)
    (e : Fin k → Nat) (hm : Nat.Prime (4*termValue m e+1)) :
    readGaussian (finiteValue (num N) K p m a b tpos tneg den) e =
      roundedPrefix (fun n => character (termValue m e) hm n) N (termValue K e) (termValue p e)
        (termValue a e) (termValue b e) (termValue tpos e) (termValue tneg e) (termValue den e) := by
  induction N with
  | zero =>
    rw [show (num 0 : PTm k) = zero from rfl, readGaussian_congr e (ComplexQuarticEvaluator.prefix_zero K p m a b tpos tneg den),
      GaussianRationalHorner.qzero, roundedPrefix, Finset.sum_range_zero]
    change readGaussian (GaussianRationalHorner.ofGaussian (code (ZT.ofNat zero) (ZT.ofNat zero)) one) e = 0
    rw [read_ofGaussian _ _ _ e (le_refl one), readInteger_nat, eval_zero, Nat.cast_zero, zero_div]
    rfl
  | succ N ih =>
    rw [show (num (N+1) : PTm k) = succ (num N) from rfl,
      readGaussian_congr e (ComplexQuarticEvaluator.prefix_succ (num N) K p m a b tpos tneg den),
      read_qadd, ih, summand, read_qmul, read_weightedClass _ _ _ _ _ e hm,
      readPhase_terms, eval_succ, eval_num]
    exact (Finset.sum_range_succ _ _).symm

/-- The host value obtained by calling the compiled PR evaluator with the
supplied numerical cutoff and packed run-time inputs. -/
noncomputable def standardPrefix (N K p m a b tpos tneg den : Nat) : ℂ :=
  readGaussian (ap2 prefixF (var 0 : PTm 9) (data (var 1) (var 2) (var 3) (var 4)
    (var 5) (var 6) (var 7) (var 8))) ![N,K,p,m,a,b,tpos,tneg,den]

/-- Exact standard-model readback of the original PR program. -/
theorem standardPrefix_eq_roundedPrefix (N K p m a b tpos tneg den : Nat)
    (hm : Nat.Prime (4*m+1)) :
    standardPrefix N K p m a b tpos tneg den =
      roundedPrefix (fun n => character m hm n) N K p a b tpos tneg den := by
  let e : Fin 9 → Nat := ![N,K,p,m,a,b,tpos,tneg,den]
  let v : PTm 9 := finiteValue (var 0) (var 1) (var 2) (var 3) (var 4)
    (var 5) (var 6) (var 7) (var 8)
  let σ : Fin 9 → PTm 9 := Fin.cases (num N) (fun i => var i.succ)
  have h : ∀ j, termValue (σ j) e = e j := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact eval_num N e
    · simp only [σ, Fin.cases_succ, eval_var]
  have hv : Syn.subst σ v =
      finiteValue (num N) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) := by
    simp only [v, ComplexQuarticEvaluator.subst_finiteValue, Syn.subst_var]
    rfl
  unfold standardPrefix
  rw [readGaussian_congr e (ComplexQuarticEvaluator.prefix_at _ _ _ _ _ _ _ _ _)]
  change readGaussian v e = _
  rw [← show (fun j => termValue (σ j) e) = e from funext h, ← StandardGaussian.readGaussian_subst, hv]
  exact read_finite_num N (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) e hm

/-- The finite ordered Dirichlet sum at the run-time complex argument. -/
noncomputable def exactPrefix (f : Nat → ℂ) (N : Nat) (s : ℂ) : ℂ :=
  ∑ i ∈ Finset.range N, LSeries.term f s (i+1)

private theorem phase_norm (n tpos tneg den : Nat) : ‖exactPhase n tpos tneg den‖ = 1 := by
  have h : -Complex.I * (imaginaryArgument tpos tneg den : ℂ) * (Real.log n : ℂ) =
      ((-imaginaryArgument tpos tneg den * Real.log n : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [exactPhase, h, Complex.norm_exp_ofReal_mul_I]

private theorem exact_term_factor (f : Nat → ℂ) (n a b tpos tneg den : Nat) (hn : 0 < n) :
    LSeries.term f (argument a b tpos tneg den) n =
      LSeries.term f (realArgument a b : ℂ) n * exactPhase n tpos tneg den := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : ((n : ℂ) ^ ((imaginaryArgument tpos tneg den : ℂ)*Complex.I))⁻¹ =
      exactPhase n tpos tneg den := by
    rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.exp_neg, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ (n : ℝ)), exactPhase]
    congr 1
    ring
  rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne', argument,
    Complex.cpow_add _ _ hnC, ← div_div, div_eq_mul_inv (_ / _) _, e]

theorem rounded_weight_bound (K a b n : Nat) : ‖(roundedWeight K a b n : ℂ)‖ ≤ 1 := by
  let e : Fin 4 → Nat := ![K,a,b,n]
  have h := (holds_le _ _ e).1 (naturalTerms_sound
    (rw_le (Γ := []) (var 0 : PTm 4) (var 1) (var 2) (var 3)) e (by simp))
  rw [eval_weight, eval_pw, eval_two] at h
  change RootWeightReading.weight K a b n ≤ 2^K at h
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold roundedWeight; positivity), roundedWeight]
  apply (div_le_one (by positivity)).2
  exact_mod_cast h

/-- One joint root-and-phase approximation costs at most the sum of one
unit of each input precision. -/
theorem term_error (f : Nat → ℂ) (K p a b n tpos tneg den : Nat)
    (hb : 0 < b) (hn : 0 < n) (hf : ‖f n‖ ≤ 1)
    (hp : ‖exactPhase n tpos tneg den - observedPhase p n tpos tneg den‖ ≤ 1 / (2 : ℝ)^p) :
    ‖LSeries.term f (argument a b tpos tneg den) n -
      f n * (roundedWeight K a b n : ℂ) * observedPhase p n tpos tneg den‖ ≤
        1 / (2 : ℝ)^K + 1 / (2 : ℝ)^p := by
  let T := LSeries.term f (realArgument a b : ℂ) n
  let W := f n * (roundedWeight K a b n : ℂ)
  let Φ := exactPhase n tpos tneg den
  let Ψ := observedPhase p n tpos tneg den
  rw [exact_term_factor f n a b tpos tneg den hn]
  change ‖T*Φ - W*Ψ‖ ≤ _
  have e : T*Φ - W*Ψ = (T-W)*Φ + W*(Φ-Ψ) := by ring
  have hW : ‖W‖ ≤ 1 := by
    rw [norm_mul]
    simpa using mul_le_mul hf (rounded_weight_bound K a b n) (norm_nonneg _) (by norm_num)
  have ht : ‖T-W‖ ≤ 1 / (2 : ℝ)^K :=
    (RootWeightReading.lSeries_term_error f K a b n hb hn).trans
      (div_le_div_of_nonneg_right hf (by positivity))
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, show ‖Φ‖ = 1 from phase_norm _ _ _ _, mul_one]
  exact add_le_add ht (mul_le_of_le_one_left (norm_nonneg _) hW |>.trans hp)

/-- Compiled finite observations approximate the actual complex Dirichlet
prefix. The only phase input is identification of the limits at the
positive indices used by this particular finite sum. -/
theorem standardPrefix_error_of_phaseLimits (N K p m a b tpos tneg den : Nat)
    (hm : Nat.Prime (4*m+1)) (hb : 0 < b) (hphase : phaseLimits N tpos tneg den) :
    ‖exactPrefix (fun n => character m hm n) N (argument a b tpos tneg den) -
      standardPrefix N K p m a b tpos tneg den‖ ≤ (N : ℝ) / (2 : ℝ)^K + (N : ℝ) / (2 : ℝ)^p := by
  rw [standardPrefix_eq_roundedPrefix _ _ _ _ _ _ _ _ _ hm, exactPrefix, roundedPrefix, ← Finset.sum_sub_distrib]
  apply _root_.le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ i ∈ Finset.range N, (1 / (2 : ℝ)^K + 1 / (2 : ℝ)^p) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hn := Nat.succ_pos i
      exact term_error _ K p a b (i+1) tpos tneg den hb hn
        ((character m hm).norm_le_one (i+1 : ℕ))
        (observedPhase_error p hn (Nat.succ_le_of_lt (Finset.mem_range.1 hi)) hphase)
    _ = _ := by simp [div_eq_mul_inv]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticTableReading
