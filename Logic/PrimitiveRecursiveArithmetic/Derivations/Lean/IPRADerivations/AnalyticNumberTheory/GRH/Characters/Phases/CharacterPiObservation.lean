import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianFiniteFolds
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

/-!
# Rational Machin observations for character phases

Two finite alternating arctangent sums give explicit dyadic error for
π. Every summand uses a single natural denominator and a signed
Gaussian numerator with zero imaginary coordinate.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterPiObservation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic
open StandardGaussian (readGaussian readGaussian_congr readInteger readInteger_nat readGaussian_represented_model)
open StandardGaussianFiniteFolds (read_sum eval_numeral naturalPoint read_naturalPoint)
open ComplexLogarithmRemainder (code re im)
open ComplexPhaseReading (read_qadd read_qmul)
open GaussianRationalHorner (ofGaussian qmul qadd canonical)
open GaussianRationalFiniteSum (sum)
open scoped BigOperators Fm

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def sign (i : PTm k) : ZT k := ⟨monus one (rem i two),rem i two⟩
private def exponent (i : PTm k) : PTm k := succ (two*i)
def arctanTerm (b i : PTm k) : PTm k :=
  ofGaussian (code (sign i) (ZT.ofNat zero)) (exponent i*pw b (exponent i))
def arctanBody : PTm 2 := arctanTerm (var 1) (var 0)

def arctanSample (b p : PTm k) : PTm k := sum arctanBody p b

private def minusFour : PTm k :=
  ofGaussian (code ⟨zero,num 4⟩ (ZT.ofNat zero)) one

/-- An explicit rational value with error at most `2^-p`. -/
def piSample (p : PTm k) : PTm k :=
  let stage := p+num 5
  qadd (qmul (naturalPoint (num 16)) (arctanSample (num 5) stage))
    (qmul minusFour (arctanSample (num 239) stage))

ipra_subst sign [ZT.subst]
ipra_subst exponent
theorem subst_arctanTerm {m : ℕ} (σ : Fin k → PTm m) (b i : PTm k) :
    Syn.subst σ (arctanTerm b i) = arctanTerm (Syn.subst σ b) (Syn.subst σ i) := by
  unfold arctanTerm
  rw [GaussianRationalHorner.subst_ofGaussian,ComplexLogarithmRemainder.subst_code,subst_sign]
  simp only [ZT.subst,ZT.ofNat,ConciseIPRA.PTm.subst_zero,LeanProofs.IPRA.PTm.subst_mul,
    pw,subst_ap2,subst_exponent]
ipra_subst arctanSample [GaussianRationalFiniteSum.subst_sum]
ipra_subst minusFour [ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat,num]
ipra_subst naturalPoint [ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat]
theorem subst_piSample {m : ℕ} (σ : Fin k → PTm m) (p : PTm k) :
    Syn.subst σ (piSample p) = piSample (Syn.subst σ p) := by
  simp only [piSample,GaussianRationalHorner.subst_qadd,GaussianRationalHorner.subst_qmul,
    subst_arctanSample,subst_naturalPoint,subst_minusFour,LeanProofs.IPRA.PTm.subst_add,LeanProofs.IPRA.PTm.subst_num]

theorem piSample_canonical (p : PTm k) : Γ ⊢[PRAAx] canonical (piSample p) :=
  GaussianRationalHorner.qadd_canonical _ _

theorem arctan_body_at (i b : PTm k) : Γ ⊢[PRAAx] inst2 arctanBody i b ≐ arctanTerm b i := by
  simp only [inst2,arctanBody,subst_arctanTerm,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

/-- The literal summand has a signed unit numerator on the real axis. -/
private theorem sign_normSq (i : PTm k) :
    Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq (code (sign i) (ZT.ofNat zero)) ≐ one := by
  let r := rem i two
  have hr : Γ ⊢[PRAAx] lt r two := (div_mod_at (x := i) (Prf.eqRefl (succ one))).andE₂
  refine .orE (zero_or_succ r) ?_ ?_
  · have hzero : (r ≐ zero) :: Γ ⊢[PRAAx] r ≐ zero := Prf.hyp0
    have hpos := (congrMonus (Prf.eqRefl one) hzero).eqTrans (monus_zero one)
    apply deriveNat
    rw [ComplexLogarithmRemainder.normSq_eval, ComplexLogarithmRemainder.eval_re_code,
      ComplexLogarithmRemainder.eval_im_code]
    change (Groth.ι (IPRA.Q.mk _ (monus one r)) - Groth.ι (IPRA.Q.mk _ r)) ^ 2 +
      ZT.toZ _ (ZT.ofNat zero) ^ 2 = _
    rw [natEq hpos, natEq hzero]
    ipra_simps
    ring
  · have hrpos : (r ≐ succ (pred r)) :: Γ ⊢[PRAAx] r ≐ succ (pred r) := Prf.hyp0
    have hone := le_antisymm (Order.le_of_lt_succ hr.wk) (Common.one_le_of_pos hrpos)
    have hpos := (congrMonus (Prf.eqRefl one) hone).eqTrans (monus_self one)
    apply deriveNat
    rw [ComplexLogarithmRemainder.normSq_eval, ComplexLogarithmRemainder.eval_re_code,
      ComplexLogarithmRemainder.eval_im_code]
    change (Groth.ι (IPRA.Q.mk _ (monus one r)) - Groth.ι (IPRA.Q.mk _ r)) ^ 2 +
      ZT.toZ _ (ZT.ofNat zero) ^ 2 = _
    rw [natEq hpos, natEq hone]
    ipra_simps
    ring

/-- Keep the exact positive denominator of a finite arctangent summand. -/
theorem arctan_term_exact_bound (b i : PTm k) (hb : Γ ⊢[PRAAx] le one b) :
    let e := succ (two*i)
    Γ ⊢[PRAAx] GaussianRationalMetric.bounded (arctanTerm b i) one (e*pw b e) := by
  intro e
  have hd : Γ ⊢[PRAAx] le one (e*pw b e) :=
    GaussianRationalHorner.positive_product _ _ (Common.one_le_succ _)
      (GaussianFactorBudget.power_positive _ _ hb)
  exact GaussianRationalMetric.bounded_of_same_denominator hd
    (GaussianRationalHorner.ofGaussian_represents _ _ hd)
    (le_congr (sign_normSq i).eqSymm (one_mul one).eqSymm (le_refl one))

/-- The literal arctangent summand has magnitude at most `1/(b*8^i)`
for a base of at least five. -/
theorem arctanTerm_bound (b i : PTm k) (hb : Γ ⊢[PRAAx] le (num 5) b) :
    Γ ⊢[PRAAx] GaussianRationalMetric.bounded (arctanTerm b i) one (b*pw (num 8) i) := by
  have hb₁ : Γ ⊢[PRAAx] le one b := le_trans (le_of_eq_add (d := num 4) (by ipra_ring)) hb
  have h8 : Γ ⊢[PRAAx] le (num 8) (b*b) := by
    have h25 : Γ ⊢[PRAAx] le (num 5*num 5) (b*b) :=
      le_trans (mul_le_mul_right (num 5) hb) (mul_le_mul_left b hb)
    exact le_trans (le_of_eq_add (d := num 17) (by ipra_ring)) h25
  have hgeo : Γ ⊢[PRAAx] le one (b*pw (num 8) i) :=
    GaussianRationalHorner.positive_product _ _ hb₁
      (GaussianFactorBudget.power_positive _ _ (le_of_eq_add (d := num 7) (by ipra_ring)))
  have hden : Γ ⊢[PRAAx] le (b*pw (num 8) i) (exponent i*pw b (exponent i)) := by
    have hpower : Γ ⊢[PRAAx] b*pw (b*b) i ≐ pw b (exponent i) := by
      unfold exponent
      exact (mul_comm _ _).eqTrans
        ((congrMul ((congrAp2 powF (.eqRefl i) (Common.pw_two b).eqSymm).eqTrans
          (pw_pow b two i)) (.eqRefl b)).eqTrans (pw_succ _ _).eqSymm)
    have he : Γ ⊢[PRAAx] le one (exponent i) :=
      le_of_eq_add (d := two*i) (by unfold exponent; ipra_ring)
    exact le_trans (le_congr (.eqRefl _) hpower (mul_le_mul_left b (pw_le_pw i h8)))
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (pw b (exponent i)) he))
  exact GaussianCoefficientNameBounds.bounded_radius_mono_den hgeo hden
    (arctan_term_exact_bound b i hb₁)

/-- The generated finite-sum body satisfies the same uniform summand bound. -/
theorem arctan_body_bound (i b : PTm k) (hb : Γ ⊢[PRAAx] le (num 5) b) :
    Γ ⊢[PRAAx] GaussianRationalMetric.bounded (inst2 arctanBody i b) one (b*pw (num 8) i) :=
  GaussianRationalReciprocal.bound_congr (arctan_body_at i b).eqSymm
    (.eqRefl _) (.eqRefl _) (arctanTerm_bound b i hb)

theorem arctanSample_succ (b p : PTm k) :
    Γ ⊢[PRAAx] arctanSample b (succ p) ≐ qadd (arctanSample b p) (arctanTerm b p) :=
  (GaussianRationalFiniteSum.sum_succ arctanBody p b).eqTrans
    (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _) (arctan_body_at p b))

/-- The signed real numerator of the literal Machin summand. -/
abbrev arctanNumerator (i : PTm k) : PTm k := code (sign i) (ZT.ofNat zero)

theorem arctanNumerator_normSq (i : PTm k) :
    Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq (arctanNumerator i) ≐ one :=
  sign_normSq i

/-- Real numerator and positive denominator represented by the actual summand. -/
theorem arctanTerm_represents (b i : PTm k)
    (hd : Γ ⊢[PRAAx] le one (succ (two*i)*pw b (succ (two*i)))) :
    Γ ⊢[PRAAx] GaussianRationalHorner.represents (arctanTerm b i) (arctanNumerator i)
      (succ (two*i)*pw b (succ (two*i))) :=
  GaussianRationalHorner.ofGaussian_represents _ _ hd

private theorem read_sign (i : PTm k) (e : Fin k → ℕ) :
    readInteger (sign i) e = (-1 : ℝ)^(termValue i e) := by
  have hOne : termValue (one : PTm k) e = 1 := rfl
  rw [sign,readInteger,eval_monus,eval_rem _ _ _ (by rw [eval_two]; decide),eval_two,hOne,neg_one_pow_eq_pow_mod_two]
  have hi := Nat.mod_lt (termValue i e) (by decide : 0 < 2)
  rcases (show termValue i e % 2 = 0 ∨ termValue i e % 2 = 1 by omega) with h | h <;> simp [h]

theorem read_fraction (x y : ZT k) (d : PTm k) (e : Fin k → ℕ) (hd : 0 < termValue d e) :
    readGaussian (ofGaussian (code x y) d) e =
      ⟨readInteger x e/(termValue d e : ℝ), readInteger y e/(termValue d e : ℝ)⟩ := by
  have h := GaussianRationalHorner.ofGaussian_represents (Γ := [le one d]) (code x y) d Prf.hyp0
  have hc : naturalTerms.Holds (le one d) e := (holds_le _ _ e).2 hd
  have hread := readGaussian_represented_model _ _ _ e (naturalTerms_sound h e (by simpa using hc)) hd
  have hcode := StandardGaussian.read_code x y e
  rw [hread,hcode.1,hcode.2]

/-- A positive denominator reads a signed real Gaussian numerator as its rational quotient. -/
theorem read_real_fraction (x : ZT k) (d : PTm k) (e : Fin k → ℕ) (hd : 0 < termValue d e) :
    readGaussian (ofGaussian (code x (ZT.ofNat zero)) d) e =
      ((readInteger x e/(termValue d e : ℝ) : ℝ) : ℂ) := by
  rw [read_fraction _ _ _ _ hd,readInteger_nat,eval_zero,Nat.cast_zero,_root_.zero_div]
  rfl

private noncomputable def partialArctan (x : ℝ) (p : ℕ) : ℝ :=
  ∑ i ∈ Finset.range p, (-1 : ℝ)^i*x^(2*i+1)/(2*(i : ℝ)+1)

private theorem read_term (b i : PTm k) (e : Fin k → ℕ) (hb : 0 < termValue b e) :
    readGaussian (arctanTerm b i) e =
      (((-1 : ℝ)^(termValue i e)*((termValue b e : ℝ)⁻¹)^(2*termValue i e+1)/
        (2*(termValue i e : ℝ)+1) : ℝ) : ℂ) := by
  have hd : 0 < termValue (exponent i*pw b (exponent i)) e := by
    rw [exponent,eval_mul,eval_pw,eval_succ,eval_mul,eval_two]
    exact Nat.mul_pos (Nat.succ_pos _) (pow_pos hb _)
  rw [arctanTerm,read_real_fraction _ _ _ hd,read_sign,eval_mul,eval_pw,exponent,eval_succ,eval_mul,eval_two]
  push_cast
  simp only [inv_pow,div_eq_mul_inv,mul_inv_rev]
  ring

theorem read_arctanSample (b p : PTm k) (e : Fin k → ℕ) (hb : 0 < termValue b e) :
    readGaussian (arctanSample b p) e = (partialArctan (termValue b e : ℝ)⁻¹ (termValue p e) : ℂ) := by
  rw [arctanSample,read_sum,partialArctan,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [readGaussian_congr e (arctan_body_at (num i) b),read_term _ _ _ hb,eval_numeral]

private theorem read_minusFour (e : Fin k → ℕ) : readGaussian (minusFour : PTm k) e = -4 := by
  have hOne : termValue (one : PTm k) e = 1 := rfl
  rw [minusFour,read_real_fraction _ _ _ (by rw [hOne]; decide),readInteger,eval_zero,eval_numeral,hOne]
  norm_num

private theorem read_piSample (p : PTm k) (e : Fin k → ℕ) :
    readGaussian (piSample p) e =
      ((16*partialArctan (5 : ℝ)⁻¹ (termValue p e+5)-4*partialArctan (239 : ℝ)⁻¹ (termValue p e+5) : ℝ) : ℂ) := by
  rw [piSample,read_qadd,read_qmul,read_qmul,read_naturalPoint,read_minusFour,
    read_arctanSample _ _ _ (by rw [eval_numeral]; decide),
    read_arctanSample _ _ _ (by rw [eval_numeral]; decide)]
  simp only [eval_add,eval_numeral,Nat.cast_ofNat,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

private theorem partialArctan_error {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/5) (p : ℕ) :
    |partialArctan x p-Real.arctan x| ≤ (1/2 : ℝ)^p := by
  let f := fun i : ℕ => x^(2*i+1)/(2*(i : ℝ)+1)
  have hf₀ (i : ℕ) : 0 ≤ f i := by unfold f; positivity
  have hx₁ : x ≤ 1 := hx'.trans (by norm_num)
  have hmon : Antitone f := by
    intro i j hij
    unfold f
    have h := pow_le_pow_of_le_one hx hx₁ (by omega : 2*i+1 ≤ 2*j+1)
    exact (div_le_div_of_nonneg_right h (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.succ_le_succ (Nat.mul_le_mul_left 2 hij)))
  have hg : Summable (fun i : ℕ => x*(x^2)^i) :=
    (summable_geometric_of_lt_one (by positivity : 0 ≤ x^2) (by nlinarith only [hx,hx',sq_nonneg x])).mul_left x
  have hsum : Summable f := by
    refine Summable.of_nonneg_of_le hf₀ (fun i => ?_) hg
    have he : x^(2*i+1) = x*(x^2)^i := by rw [pow_succ,pow_mul,_root_.mul_comm]
    unfold f
    rw [he]
    exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hseries : HasSum (fun i : ℕ => (-1 : ℝ)^i*f i) (Real.arctan x) := by
    simpa only [f,← mul_div_assoc,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
      (Real.hasSum_arctan (show ‖x‖ < 1 by rw [Real.norm_eq_abs,abs_of_nonneg hx]; linarith only [hx']))
  have herr := alternating_series_error_bound f hmon hsum p
  rw [hseries.tsum_eq,abs_sub_comm] at herr
  have hbound : f p ≤ (1/2 : ℝ)^p := by
    refine (div_le_self (pow_nonneg hx (2*p+1)) (by linarith [Nat.cast_nonneg (α := ℝ) p])).trans ?_
    exact (pow_le_pow_of_le_one hx hx₁ (by omega)).trans
      (pow_le_pow_left₀ hx (hx'.trans (by norm_num)) _)
  simpa only [partialArctan,f,mul_div_assoc] using herr.trans hbound

theorem piSample_im (p : PTm k) (e : Fin k → ℕ) : (readGaussian (piSample p) e).im = 0 := by
  rw [read_piSample,Complex.ofReal_im]

/-- The literal rational Machin observation attains the promised dyadic error. -/
theorem piSample_error (p : PTm k) (e : Fin k → ℕ) :
    ‖readGaussian (piSample p) e-(Real.pi : ℂ)‖ ≤ (1/2 : ℝ)^(termValue p e) := by
  let N := termValue p e+5
  let A := partialArctan (5 : ℝ)⁻¹ N-Real.arctan (5 : ℝ)⁻¹
  let B := partialArctan (239 : ℝ)⁻¹ N-Real.arctan (239 : ℝ)⁻¹
  have hA : |A| ≤ (1/2 : ℝ)^N := partialArctan_error (by norm_num) (by norm_num) _
  have hB : |B| ≤ (1/2 : ℝ)^N := partialArctan_error (by norm_num) (by norm_num) _
  have hπ : Real.pi = 16*Real.arctan (5 : ℝ)⁻¹-4*Real.arctan (239 : ℝ)⁻¹ := by
    linarith only [Real.four_mul_arctan_inv_5_sub_arctan_inv_239]
  rw [read_piSample,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,hπ]
  change |(16*partialArctan (5 : ℝ)⁻¹ N-4*partialArctan (239 : ℝ)⁻¹ N)-_| ≤ _
  have he : (16*partialArctan (5 : ℝ)⁻¹ N-4*partialArctan (239 : ℝ)⁻¹ N)-
      (16*Real.arctan (5 : ℝ)⁻¹-4*Real.arctan (239 : ℝ)⁻¹) = (16 : ℝ)*A+(-4)*B := by
    unfold A B
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  norm_num only [abs_of_nonneg (show (0 : ℝ) ≤ 16 by norm_num),abs_neg,
    abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num)]
  have hh := _root_.add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 16))
    (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 4))
  refine hh.trans ?_
  unfold N
  rw [pow_add]
  norm_num
  nlinarith only [show 0 ≤ (1/2 : ℝ)^(termValue p e) by positivity]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterPiObservation
