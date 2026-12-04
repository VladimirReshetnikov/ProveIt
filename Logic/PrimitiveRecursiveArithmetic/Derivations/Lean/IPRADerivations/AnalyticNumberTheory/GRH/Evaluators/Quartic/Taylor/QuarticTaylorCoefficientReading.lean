import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorCoefficientProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorApproximation
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianFiniteFolds

/-!
# Exact reading of the finite quartic Taylor coefficient program

The coefficient program reads as the finite positive-index Dirichlet
coefficient sum using the actual harmonic logarithm observation.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorCoefficientReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic
open StandardGaussian (readGaussian readGaussian_congr read_ofGaussian readInteger readInteger_nat
  readGaussian_represented_model)
open StandardGaussianDistance (readGaussianInteger)
open StandardGaussianFiniteFolds (read_sum eval_numeral)
open ComplexPhaseReading (read_qmul read_power)
open QuarticTaylorCoefficientProgram
open QuarticCharacterReading (character)
open scoped BigOperators Fm

variable {k : ℕ}

theorem eval_anchor (J : PTm k) (e : Fin k → ℕ) :
    termValue (anchor J) e = QuarticTaylorApproximation.anchor (termValue J e) := by
  rw [anchor,eval_mul,eval_pw,eval_pw,eval_two,eval_add,eval_numeral,eval_numeral,
    QuarticTaylorApproximation.anchor]
  norm_num

/-- Real reading of the actual logarithm observation at stage p. -/
noncomputable def logObservation (p n : ℕ) : ℝ :=
  let Q := 4*2^p
  (harmonic (Q*n) : ℝ)-harmonic Q

private theorem read_negativeLog (p n : PTm k) (e : Fin k → ℕ) (hn : 0 < termValue n e) :
    readGaussian (negativeLog p n) e = (-(logObservation (termValue p e) (termValue n e)) : ℝ) := by
  rw [negativeLog,read_qmul,HarmonicLogReading.read_logSample p n e hn]
  have hneg : readGaussian (GaussianRationalHorner.ofGaussian
      (ComplexLogarithmRemainder.code (⟨zero,one⟩ : ZT k) (ZT.ofNat zero)) one) e = -1 := by
    rw [read_ofGaussian _ _ _ e (le_refl one),readInteger_nat,eval_zero]
    apply Complex.ext <;> simp [readInteger,one,eval_zero,eval_succ]
  rw [hneg,logObservation]
  push_cast
  ring

/-- Read the Taylor summand with an arbitrary Gaussian integer numerator.
The shared denominator and harmonic observation are independent of the character. -/
theorem read_weighted_numerator (z p a j n : PTm k) (e : Fin k → ℕ) (hn : 0 < termValue n e) :
    readGaussian (GaussianRationalHorner.qmul
      (GaussianRationalHorner.ofGaussian z (pw n a*Products.fact j))
      (GaussianRationalReciprocal.power (negativeLog p n) j)) e =
      (readGaussianInteger z e /
        ((termValue n e : ℂ)^(termValue a e)*((termValue j e).factorial : ℂ))) *
      (-(logObservation (termValue p e) (termValue n e) : ℂ))^(termValue j e) := by
  let d := pw n a * Products.fact j
  have hd : 0 < termValue d e := by
    dsimp only [d,Products.fact]
    rw [eval_mul,eval_pw,eval_factF]
    exact Nat.mul_pos (pow_pos hn _) (Nat.factorial_pos _)
  have hval : naturalTerms.Holds (le one d) e := (holds_le _ _ e).2 (by change 1 ≤ termValue d e; omega)
  have hrep := GaussianRationalHorner.ofGaussian_represents (Γ := [le one d]) z d Prf.hyp0
  have hr := naturalTerms_sound hrep e (by simpa using hval)
  have hread : readGaussian (GaussianRationalHorner.ofGaussian z d) e =
      readGaussianInteger z e / (termValue d e : ℂ) := by
    rw [readGaussian_represented_model _ _ _ e hr hd]
    apply Complex.ext
    · exact (Complex.div_natCast_re (readGaussianInteger z e) (termValue d e)).symm
    · exact (Complex.div_natCast_im (readGaussianInteger z e) (termValue d e)).symm
  rw [read_qmul,read_power,read_negativeLog p n e hn,hread]
  dsimp only [d,Products.fact]
  rw [eval_mul,eval_pw,eval_factF]
  simp only [Nat.cast_mul,Nat.cast_pow,Complex.ofReal_neg]

/-- Exact readback of one positive-index summand. -/
theorem read_summand (p m a j n : PTm k) (e : Fin k → ℕ)
    (hm : Nat.Prime (4*termValue m e+1)) (hn : 0 < termValue n e) :
    readGaussian (summand p m a j n) e =
      (character (termValue m e) hm (termValue n e) /
        ((termValue n e : ℂ)^(termValue a e)*((termValue j e).factorial : ℂ))) *
      (-(logObservation (termValue p e) (termValue n e) : ℂ))^(termValue j e) := by
  rw [summand,read_weighted_numerator _ p a j n e hn,
    ComplexQuarticTableReading.read_classCode m n e hm]

/-- Exact reading of the original finite fold at arbitrary object inputs. -/
theorem read_coefficient (N p m a j : PTm k) (e : Fin k → ℕ)
    (hm : Nat.Prime (4*termValue m e+1)) :
    readGaussian (coefficient N p m a j) e =
      ∑ i ∈ Finset.range (termValue N e),
        (character (termValue m e) hm (i+1 : ℕ) /
          (((i+1 : ℕ) : ℂ)^(termValue a e)*((termValue j e).factorial : ℂ))) *
        (-(logObservation (termValue p e) (i+1) : ℂ))^(termValue j e) := by
  rw [coefficient,read_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [readGaussian_congr e (body_at (num i) p m a j),read_summand p m a j _ e hm
    (by rw [eval_succ,eval_numeral]; omega),eval_succ,eval_numeral]

/-- Standard-model value of the compiled five-input primitive-recursive function. -/
noncomputable def standardCoefficient (N p m J j : ℕ) : ℂ :=
  readGaussian (ConciseIPRA.PTm.app coefficientF
    ![var 0,var 1,var 2,var 3,var 4]) ![N,p,m,J,j]

theorem standardCoefficient_eq (N p m J j : ℕ) (hm : Nat.Prime (4*m+1)) :
    standardCoefficient N p m J j =
      ∑ i ∈ Finset.range N,
        (character m hm (i+1 : ℕ) /
          (((i+1 : ℕ) : ℂ)^(QuarticTaylorApproximation.anchor J)*(j.factorial : ℂ))) *
        (-(logObservation p (i+1) : ℂ))^j := by
  let e : Fin 5 → ℕ := ![N,p,m,J,j]
  unfold standardCoefficient
  rw [readGaussian_congr e (coefficient_at (var 0) (var 1) (var 2) (var 3) (var 4)),
    read_coefficient _ _ _ _ _ e (show Nat.Prime (4*termValue (var 2) e+1) from hm),eval_anchor]
  rfl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorCoefficientReading
