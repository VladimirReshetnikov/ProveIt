import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterPiObservation
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.ComplexExponentialTaylor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
# Rational observations of arbitrary roots of unity

A residue exponent at any positive order gives one Gaussian-rational
observation using the literal Machin sum and a finite exponential sum.
The explicit error bound applies uniformly to the whole exponent range.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootObservation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open Complex DirichletCharacter StandardArithmetic
open StandardGaussian (readGaussian readGaussian_congr readInteger_nat)
open StandardGaussianFiniteFolds (eval_numeral)
open ComplexPhaseReading (read_qmul read_scalarSum)
open ComplexLogarithmRemainder (code)
open GaussianRationalHorner (ofGaussian qmul canonical)
open GaussianRationalPolynomialExponential (scalarSum)
open CharacterPiObservation (piSample piSample_im piSample_error read_fraction)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The actual rational point used as the input to the finite exponential. -/
def phaseInput (p h r : PTm k) : PTm k :=
  qmul (ofGaussian (code (ZT.ofNat zero) (ZT.ofNat (two*r))) h) (piSample (p+num 3))

/-- The scalar sum includes its final degree, yielding exactly `22+p` terms. -/
def rootSample (p h r : PTm k) : PTm k := scalarSum (phaseInput p h r) (num 21+p)

ipra_subst phaseInput [CharacterPiObservation.subst_piSample,ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat,LeanProofs.IPRA.PTm.subst_num]
ipra_subst rootSample [GaussianRationalPolynomialExponential.subst_scalarSum,LeanProofs.IPRA.PTm.subst_num]

theorem rootSample_canonical (p h r : PTm k) : Γ ⊢[PRAAx] canonical (rootSample p h r) :=
  GaussianRationalFiniteSum.sum_canonical GaussianRationalPolynomialExponential.scalarBody _ _

noncomputable def rootValue (h r : ℕ) : ℂ :=
  Complex.exp (((2*Real.pi*(r : ℝ)/(h : ℝ) : ℝ) : ℂ)*Complex.I)

private theorem read_phaseInput (p h r : PTm k) (e : Fin k → ℕ) (hh : 0 < termValue h e) :
    readGaussian (phaseInput p h r) e =
      (((2*(termValue r e : ℝ)/(termValue h e : ℝ)*
        (readGaussian (piSample (p+num 3)) e).re : ℝ) : ℂ)*Complex.I) := by
  let P := readGaussian (piSample (p+num 3)) e
  have hP : P.im = 0 := piSample_im _ _
  have hPc : ((P.re : ℝ) : ℂ) = P := Complex.ext rfl hP.symm
  rw [phaseInput,read_qmul,read_fraction _ _ _ _ hh,readInteger_nat,readInteger_nat,eval_zero,
    eval_mul,eval_two,Nat.cast_zero,Nat.cast_mul,Nat.cast_ofNat,_root_.zero_div]
  change (⟨0,2*(termValue r e : ℝ)/(termValue h e : ℝ)⟩ : ℂ)*P = _
  have hz : (⟨0,2*(termValue r e : ℝ)/(termValue h e : ℝ)⟩ : ℂ) =
    (((2*(termValue r e : ℝ)/(termValue h e : ℝ) : ℝ) : ℂ)*Complex.I) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  rw [hz,← hPc,Complex.ofReal_mul]
  ring

/-- The literal root observation attains the requested dyadic complex accuracy. -/
theorem rootSample_error (p h r : PTm k) (e : Fin k → ℕ)
    (hh : 0 < termValue h e) (hr : termValue r e < termValue h e) :
    ‖readGaussian (rootSample p h r) e-rootValue (termValue h e) (termValue r e)‖ ≤
      (1/2 : ℝ)^(termValue p e) := by
  let P := readGaussian (piSample (p+num 3)) e
  let u := termValue p e
  let τ := 2*(termValue r e : ℝ)/(termValue h e : ℝ)
  let x := τ*P.re
  let y := τ*Real.pi
  have hh' : 0 < (termValue h e : ℝ) := Nat.cast_pos.2 hh
  have hr' : (termValue r e : ℝ) ≤ termValue h e := by exact_mod_cast hr.le
  have hτ : 0 ≤ τ := by unfold τ; positivity
  have hτ₂ : τ ≤ 2 := by unfold τ; exact (div_le_iff₀ hh').2 (by nlinarith only [hr'])
  have hpi := piSample_error (p+num 3) e
  rw [eval_add,eval_numeral] at hpi
  have hre := (Complex.abs_re_le_norm (P-(Real.pi : ℂ))).trans hpi
  rw [Complex.sub_re,Complex.ofReal_re] at hre
  have hFerr : |P.re-Real.pi| ≤ (1/2 : ℝ)^(u+3) := hre
  have hF₀ : |P.re-Real.pi| ≤ 1/8 := hFerr.trans
    ((pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) (by omega : 3 ≤ u+3)).trans_eq
      (by norm_num))
  have hF : |P.re| ≤ 4 := abs_le.2 ⟨by linarith [(abs_le.1 hF₀).1,Real.pi_pos],
    by linarith [(abs_le.1 hF₀).2,Real.pi_lt_d2]⟩
  have hx : |x| ≤ 8 := by
    unfold x
    rw [abs_mul,abs_of_nonneg hτ]
    exact (mul_le_mul hτ₂ hF (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hxy : |x-y| ≤ (1/2 : ℝ)^(u+2) := by
    unfold x y
    rw [← mul_sub,abs_mul,abs_of_nonneg hτ]
    refine (mul_le_mul hτ₂ hFerr (abs_nonneg _) (by norm_num)).trans_eq ?_
    rw [show u+3 = (u+2)+1 by omega,pow_succ]
    ring
  have hstage : termValue (num 21+p) e+1 = ComplexExponentialTaylor.cutoff u := by
    unfold ComplexExponentialTaylor.cutoff u
    rw [eval_add,eval_numeral]; omega
  have heuler : rootValue (termValue h e) (termValue r e) = Complex.exp ((y : ℂ)*Complex.I) := by
    unfold rootValue y τ
    congr 3
    ring
  rw [rootSample,read_scalarSum,hstage,read_phaseInput _ _ _ _ hh,heuler]
  refine (ComplexExponentialTaylor.norm_taylor_phase_error_le u hx).trans ?_
  refine (_root_.add_le_add le_rfl hxy).trans ?_
  rw [pow_add]
  norm_num
  nlinarith only [show 0 ≤ (1/2 : ℝ)^u by positivity]

/-- Each unit value of any character modulo `q` has an exponent modulo `φ(q)`. -/
theorem exists_root_exponent {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {r : ℕ}
    (hu : IsUnit (r : ZMod q)) :
    ∃ i < q.totient, χ (r : ℕ) = rootValue q.totient i := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hh : 0 < q.totient := Nat.totient_pos.2 hq
  letI : NeZero q.totient := ⟨hh.ne'⟩
  have hc : Fintype.card (ZMod q)ˣ ≠ 0 := by rw [ZMod.card_units_eq_totient]; exact hh.ne'
  have hchar := congrArg (fun ψ : DirichletCharacter ℂ q => ψ (r : ℕ)) χ.pow_card_eq_one
  rw [MulChar.pow_apply' χ hc _,MulChar.one_apply hu,ZMod.card_units_eq_totient] at hchar
  obtain ⟨i,hi,he⟩ := (Complex.isPrimitiveRoot_exp q.totient hh.ne').eq_pow_of_pow_eq_one hchar
  refine ⟨i,hi,?_⟩
  rw [← he,rootValue,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootObservation
