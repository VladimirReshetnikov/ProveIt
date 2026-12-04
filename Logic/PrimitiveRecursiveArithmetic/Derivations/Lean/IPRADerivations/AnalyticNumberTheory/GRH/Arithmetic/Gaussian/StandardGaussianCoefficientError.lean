import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianFiniteFolds
import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianCoefficientL1
import IPRADerivations.Analysis.Polynomials.RootFinding.Deflation.FactorTransport.GaussianFactorBudget

/-!
# Standard-model reading of the Gaussian coefficient L1 budget

Read the signed rational arithmetic and actual finite coefficient fold.
The sum of coefficient L1 norms bounds the difference of Horner values
after multiplication by the radius raised to the list length.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardGaussianCoefficientError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue term_subst naturalTerms)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic
open StandardGaussian (readInteger readInteger_mul readInteger_nat readRational read_represented
  readRational_congr readGaussian)
open StandardGaussianFiniteFolds (read_eq_of_value_eq eval_numeral bufferPolynomial polynomialPrefix)
open ComplexPhaseReading (read_qadd)
open RationalSupMetric (numeratorOf denominatorOf)
open GaussianRationalL1 (qL1 scalarAbs)
open GaussianRationalMetric (qnegative qsub)
open GaussianCoefficientL1 (coefficientNorm prefixNorm subCoefficients)
open scoped BigOperators Fm

variable {n : ℕ}

private theorem read_integer_add (x y : ZT n) (e : Fin n → ℕ) :
    readInteger (x+y) e = readInteger x e+readInteger y e := by
  change (termValue (x.pos+y.pos) e : ℝ)-termValue (x.neg+y.neg) e = _
  simp only [readInteger,eval_add,Nat.cast_add]
  ring

private theorem read_integer_neg (x : ZT n) (e : Fin n → ℕ) :
    readInteger (-x) e = -readInteger x e := by
  change (termValue x.neg e : ℝ)-termValue x.pos e = _
  unfold readInteger
  ring

private theorem denominator_pos (a : PTm n) (e : Fin n → ℕ) : 0 < termValue (denominatorOf a) e := by
  rw [denominatorOf,eval_succ]
  omega

theorem read_add (a b : PTm n) (e : Fin n → ℕ) :
    readRational (RationalArithmetic.add a b) e = readRational a e+readRational b e := by
  have ha : (termValue (denominatorOf a) e : ℝ) ≠ 0 := by exact_mod_cast (denominator_pos a e).ne'
  have hb : (termValue (denominatorOf b) e : ℝ) ≠ 0 := by exact_mod_cast (denominator_pos b e).ne'
  have hd : 0 < termValue (RationalArithmetic.productDenominator a b) e := by
    rw [RationalArithmetic.productDenominator,eval_mul]
    exact Nat.mul_pos (denominator_pos a e) (denominator_pos b e)
  rw [read_represented _ _ _ e (RationalArithmetic.add_value a b) hd]
  simp only [RationalArithmetic.addNumerator,RationalArithmetic.productDenominator,read_integer_add,
    readInteger_mul,readInteger_nat,eval_mul,Nat.cast_mul,readRational]
  field_simp

theorem read_multiply (a b : PTm n) (e : Fin n → ℕ) :
    readRational (RationalArithmetic.multiply a b) e = readRational a e*readRational b e := by
  have hd : 0 < termValue (RationalArithmetic.productDenominator a b) e := by
    rw [RationalArithmetic.productDenominator,eval_mul]
    exact Nat.mul_pos (denominator_pos a e) (denominator_pos b e)
  rw [read_represented _ _ _ e (RationalArithmetic.multiply_value a b) hd]
  simp only [RationalArithmetic.productDenominator,readInteger_mul,eval_mul,Nat.cast_mul,readRational,
    mul_div_mul_comm]

private theorem read_negative (a : PTm n) (e : Fin n → ℕ) :
    readRational (RationalArithmetic.negative a) e = -readRational a e := by
  rw [read_represented _ _ _ e (RationalArithmetic.negative_value a) (denominator_pos a e),
    read_integer_neg,readRational,neg_div]

theorem read_qsub (a b : PTm n) (e : Fin n → ℕ) :
    readGaussian (qsub a b) e = readGaussian a e-readGaussian b e := by
  rw [qsub,read_qadd]
  have h : readGaussian (qnegative b) e = -readGaussian b e := by
    unfold qnegative readGaussian
    apply Complex.ext
    · exact (readRational_congr e (fst_pair _ _)).trans (read_negative _ e)
    · exact (readRational_congr e (snd_pair _ _)).trans (read_negative _ e)
  rw [h,_root_.sub_eq_add_neg]

theorem read_rationalLE (a b : PTm n) (e : Fin n → ℕ)
    (h : naturalTerms.Holds (RationalArgmin.rationalLE a b) e) :
    readRational a e ≤ readRational b e := by
  have ha : (0 : ℝ) < termValue (denominatorOf a) e := by exact_mod_cast denominator_pos a e
  have hb : (0 : ℝ) < termValue (denominatorOf b) e := by exact_mod_cast denominator_pos b e
  have hv := (holds_le _ _ e).1 h
  simp only [RationalArgmin.left,eval_mul,eval_add] at hv
  have hv' := Nat.cast_le (α := ℝ).2 hv
  push_cast at hv'
  unfold readRational
  apply (div_le_div_iff₀ ha hb).2
  simp only [readInteger,sub_mul]
  linarith only [hv']

/-- Exact standard reading of the rational comparison in both directions. -/
theorem read_rationalLE_iff (a b : PTm n) (e : Fin n → ℕ) :
    naturalTerms.Holds (RationalArgmin.rationalLE a b) e ↔ readRational a e ≤ readRational b e := by
  refine ⟨read_rationalLE a b e,fun h => ?_⟩
  have ha : (0 : ℝ) < termValue (denominatorOf a) e := by exact_mod_cast denominator_pos a e
  have hb : (0 : ℝ) < termValue (denominatorOf b) e := by exact_mod_cast denominator_pos b e
  unfold readRational at h
  have hc := (div_le_div_iff₀ ha hb).1 h
  simp only [readInteger,sub_mul] at hc
  apply (holds_le _ _ e).2
  simp only [RationalArgmin.left,eval_mul,eval_add]
  apply (Nat.cast_le (α := ℝ)).1
  push_cast
  linarith only [hc]

theorem read_eta (p q : PTm n) (e : Fin n → ℕ)
    (h : ([] : List (Fm PTm n)) ⊢[PRAAx] le one q) :
    readRational (GaussianFactorBudget.eta p q) e = (termValue p e : ℝ)/termValue q e := by
  have hq := (holds_le _ _ e).1 (LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA.naturalTerms_sound h e (by simp))
  rw [read_represented _ _ _ e (GaussianFactorBudget.eta_represents p q h) (by change 1 ≤ termValue q e at hq; omega),
    readInteger_nat]

private theorem read_scalarAbs (q : PTm n) (e : Fin n → ℕ) :
    readRational (scalarAbs q) e = |readRational q e| := by
  let u := numeratorOf q
  let D := denominatorOf q
  have hD : 0 < termValue D e := denominator_pos q e
  have hD' : (0 : ℝ) < termValue D e := by exact_mod_cast hD
  have hz := RationalIntegerNormalization.normalize_preserves_value (Γ := ([] : List (Fm PTm n)))
    (ZT.ofNat (LeanProofs.IPRA.Foundations.GapDecision.zabs u)) D (RationalArgmin.denominator_positive q)
  rw [show scalarAbs q = RationalIntegerNormalization.normalize
    (ZT.ofNat (LeanProofs.IPRA.Foundations.GapDecision.zabs u)) D from rfl,
    read_represented _ _ _ e hz hD,readInteger_nat,readRational,abs_div,abs_of_pos hD']
  congr 1
  change (termValue (monus u.pos u.neg+monus u.neg u.pos) e : ℝ) = |readInteger u e|
  simp only [eval_add,eval_monus,Nat.cast_add,readInteger]
  rcases _root_.le_total (termValue u.neg e) (termValue u.pos e) with h | h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,_root_.add_zero,Nat.cast_sub h,abs_of_nonneg]
    exact sub_nonneg.2 (by exact_mod_cast h)
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,_root_.zero_add,Nat.cast_sub h,abs_of_nonpos]
    · ring
    exact sub_nonpos.2 (by exact_mod_cast h)

theorem read_qL1 (q : PTm n) (e : Fin n → ℕ) :
    readRational (qL1 q) e = |(readGaussian q e).re|+|(readGaussian q e).im| := by
  rw [qL1,read_add,read_scalarAbs,read_scalarAbs]
  rfl

private theorem read_rational_subst {r : ℕ} (q : PTm r) (σ : Fin r → PTm n) (e : Fin n → ℕ) :
    readRational (Syn.subst σ q) e = readRational q (fun i => termValue (σ i) e) := by
  simp only [readRational,readInteger,numeratorOf,denominatorOf,← subst_fstT,← subst_sndT,
    ← PTm.subst_succ,term_subst]

private theorem read_rational_eq_of_value_eq (e : Fin n → ℕ) {u v : PTm n}
    (h : termValue u e = termValue v e) : readRational u e = readRational v e := by
  have tr (x : PTm n) : readRational x e = readRational (var 0 : PTm 1) (fun _ => termValue x e) := by
    simpa only [Syn.subst_var] using (read_rational_subst (var 0 : PTm 1) (fun _ => x) e)
  rw [tr u,tr v,h]

private theorem read_prefixNorm (C : PTm n) (j : ℕ) (e : Fin n → ℕ) :
    readRational (prefixNorm C (num j)) e = ∑ i ∈ Finset.range j, readRational (qL1 (entry C (num i))) e := by
  induction j with
  | zero =>
      rw [num,readRational_congr e (GaussianCoefficientL1.prefix_zero C),Finset.sum_range_zero]
      let zeroZ : ZT n := ZT.natLit 0
      have h0 : ([] : List (Fm PTm n)) ⊢[PRAAx] ZT.eq zeroZ (ZT.ofNat one*zeroZ) := by
        apply ZT.derive
        simp only [zeroZ,ZT.toZ_natLit,ZT.toZ_ofNat,ZT.toZ_mul]
        ipra_simps
        ring
      have he := RationalIntegerNormalization.normalize_integer zeroZ zeroZ one (le_refl one) h0
      rw [readRational_congr e he.eqSymm]
      rw [read_represented _ _ _ e (RationalIntegerNormalization.normalize_preserves_value _ _ (le_refl one))
        (show 0 < termValue (one : PTm n) e by change 0 < 1; decide)]
      have hz : readInteger zeroZ e = 0 := by simp [zeroZ,readInteger,ZT.natLit]
      rw [hz,_root_.zero_div]
  | succ j ih =>
      rw [num,readRational_congr e (GaussianCoefficientL1.prefix_succ C (num j)),
        read_add,ih,Finset.sum_range_succ]

theorem read_coefficientNorm (C : PTm n) (e : Fin n → ℕ) :
    readRational (coefficientNorm C) e = ∑ i ∈ Finset.range (termValue (length C) e),
      readRational (qL1 (entry C (num i))) e := by
  let idx := termValue (length C) e
  let A := GaussianCoefficientL1.normBody
  have h : termValue (prefixNorm C (length C)) e = termValue (prefixNorm C (num idx)) e := by
    change termValue (RationalFiniteSum.sum A (length C) C) e =
      termValue (RationalFiniteSum.sum A (num idx) C) e
    rw [← StandardArithmetic.eval_eq e (RationalFiniteSum.sum_at A (length C) C),
      ← StandardArithmetic.eval_eq e (RationalFiniteSum.sum_at A (num idx) C),
      eval_ap2,eval_ap2,eval_numeral]
  exact (read_rational_eq_of_value_eq e h).trans (read_prefixNorm C idx e)

private theorem read_sub_entry (C D N : PTm n) (i : ℕ) (e : Fin n → ℕ) (hi : i < termValue N e) :
    readGaussian (entry (subCoefficients C D N) (num i)) e =
      readGaussian (entry C (num i)) e-readGaussian (entry D (num i)) e := by
  have hh : naturalTerms.Holds (lt (num i) N) e := (holds_lt _ _ _).2 (by rw [eval_numeral]; exact hi)
  have he := eval_eq_single e hh (GaussianCoefficientL1.sub_lookup C D N (num i) Prf.hyp0)
  rw [read_eq_of_value_eq e he,read_qsub]

private theorem norm_prefix_difference (C D : PTm n) (e : Fin n → ℕ)
    (m : ℕ) {x : ℂ} {R : ℝ} (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) :
    ‖(polynomialPrefix C e m).eval x-(polynomialPrefix D e m).eval x‖ ≤
      (∑ i ∈ Finset.range m, (|(readGaussian (entry C (num i)) e-
        readGaussian (entry D (num i)) e).re|+|(readGaussian (entry C (num i)) e-
        readGaussian (entry D (num i)) e).im|))*R^m := by
  let cost i :=
    |(readGaussian (entry C (num i)) e-readGaussian (entry D (num i)) e).re|+
      |(readGaussian (entry C (num i)) e-readGaussian (entry D (num i)) e).im|
  change _ ≤ (∑ i ∈ Finset.range m, cost i)*R^m
  induction m with
  | zero => simp [polynomialPrefix]
  | succ m ih =>
      let u := (polynomialPrefix C e m).eval x-(polynomialPrefix D e m).eval x
      let v := readGaussian (entry C (num m)) e-readGaussian (entry D (num m)) e
      have hv : ‖v‖ ≤ cost m := Complex.norm_le_abs_re_add_abs_im _
      have hpow : 1 ≤ R^(m+1) := one_le_pow₀ hR
      have hR₀ : 0 ≤ R := zero_le_one.trans hR
      have hcost : 0 ≤ cost m := add_nonneg (abs_nonneg _) (abs_nonneg _)
      have hsum : 0 ≤ ∑ i ∈ Finset.range m, cost i :=
        Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
      rw [polynomialPrefix,polynomialPrefix]
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      rw [show (polynomialPrefix C e m).eval x*x+readGaussian (entry C (num m)) e-
        ((polynomialPrefix D e m).eval x*x+readGaussian (entry D (num m)) e) = u*x+v by dsimp [u,v]; ring,
        Finset.sum_range_succ]
      calc
        _ ≤ ‖u*x‖+‖v‖ := norm_add_le _ _
        _ ≤ ((∑ i ∈ Finset.range m, cost i)*R^m)*R+cost m := by
          rw [norm_mul]
          exact _root_.add_le_add (mul_le_mul ih hx (norm_nonneg _) (mul_nonneg hsum (pow_nonneg hR₀ _))) hv
        _ ≤ ((∑ i ∈ Finset.range m, cost i)*R^m)*R+cost m*R^(m+1) :=
          _root_.add_le_add le_rfl (le_mul_of_one_le_right hcost hpow)
        _ = _ := by rw [pow_succ]; ring

/-- The original coefficient error term controls the difference of the
actual buffer polynomials on a centered disk. -/
theorem norm_eval_sub_le (C D N : PTm n) (e : Fin n → ℕ)
    (hC : termValue (length C) e = termValue N e) (hD : termValue (length D) e = termValue N e)
    {x : ℂ} {R : ℝ} (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) :
    ‖(bufferPolynomial C e).eval x-(bufferPolynomial D e).eval x‖ ≤
      readRational (coefficientNorm (subCoefficients C D N)) e*R^(termValue N e) := by
  have hlen : termValue (length (subCoefficients C D N)) e = termValue N e :=
    StandardArithmetic.eval_eq e (GaussianCoefficientL1.zip_length GaussianCoefficientL1.subF C D N)
  rw [bufferPolynomial,bufferPolynomial,hC,hD,read_coefficientNorm,hlen]
  have h := norm_prefix_difference C D e (termValue N e) hR hx
  refine h.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [read_qL1,read_sub_entry C D N i e (Finset.mem_range.1 hi)]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardGaussianCoefficientError
