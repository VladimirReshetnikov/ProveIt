import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticCharacterReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorCoefficientReading

/-!
# Literal quadratic Taylor coefficient evaluator

Only the Gaussian character numerator changes. The report anchor, power
and factorial denominator, harmonic logarithm, and dyadic precision
clock are the same as for the quartic evaluator.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticTaylorCoefficient

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open GaussianRationalHorner (ofGaussian qmul canonical)
open GaussianRationalReciprocal (power)
open GaussianRationalFiniteSum (sum)
open StandardArithmetic (eval_mul eval_succ)
open StandardGaussian (readGaussian readGaussian_congr)
open StandardGaussianFiniteFolds (read_sum eval_numeral)
open QuadraticCharacterReading (character classCode read_classCode)
open QuarticTaylorCoefficientProgram (anchor negativeLog logStage)
open QuarticTaylorCoefficientReading (eval_anchor logObservation read_weighted_numerator)
open scoped BigOperators

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The retained contribution of one positive index. -/
def summand (p q a j n : PTm k) : PTm k :=
  qmul (ofGaussian (classCode q n) (pw n a*Products.fact j)) (power (negativeLog p n) j)

def data (p q a j : PTm k) : PTm k := pairT (pairT p q) (pairT a j)

def body : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  summand (fstT x) (sndT x) (fstT y) (sndT y) (succ (var 0))

def coefficient (N p q a j : PTm k) : PTm k := sum body N (data p q a j)

def cutoff (q J s : PTm k) : PTm k := q*((anchor J+one)*pw two (succ s))

def scheduledCoefficient (q J s j : PTm k) : PTm k :=
  let N := cutoff q J s
  coefficient N (logStage N j s) q (anchor J) j

/-- Four inputs are the prime modulus, report height, precision, and coefficient index. -/
def scheduledCoefficientF : PR 4 :=
  PTm.toPR (scheduledCoefficient (var 0) (var 1) (var 2) (var 3) : PTm 4)

ipra_subst summand [QuadraticCharacterReading.subst_classCode,Products.fact,QuarticTaylorCoefficientProgram.subst_negativeLog]
ipra_subst data
ipra_subst coefficient [GaussianRationalFiniteSum.subst_sum]
ipra_subst cutoff [QuarticTaylorCoefficientProgram.subst_anchor]
ipra_subst scheduledCoefficient [QuarticTaylorCoefficientProgram.subst_logStage,QuarticTaylorCoefficientProgram.subst_anchor]

theorem body_at (i p q a j : PTm k) : Γ ⊢[PRAAx]
    inst2 body i (data p q a j) ≐ summand p q a j (succ i) := by
  let x := pairT p q
  let y := pairT a j
  have hx : Γ ⊢[PRAAx] fstT (data p q a j) ≐ x := fst_pair x y
  have hy : Γ ⊢[PRAAx] sndT (data p q a j) ≐ y := snd_pair x y
  simp only [inst2,body,subst_summand,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,ConciseIPRA.PTm.subst_succ]
  ipra_congr (summand (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst hx).eqTrans (fst_pair p q), (congrSnd hx).eqTrans (snd_pair p q),
      (congrFst hy).eqTrans (fst_pair a j), (congrSnd hy).eqTrans (snd_pair a j), .eqRefl _]

theorem scheduled_coefficient_at (q J s j : PTm k) : Γ ⊢[PRAAx]
    ConciseIPRA.PTm.app scheduledCoefficientF ![q,J,s,j] ≐ scheduledCoefficient q J s j := by
  unfold scheduledCoefficientF
  refine (toPR_eq (Γ := Γ) (scheduledCoefficient (var 0) (var 1) (var 2) (var 3) : PTm 4)
    ![q,J,s,j]).eqTrans ?_
  rw [subst_scheduledCoefficient]
  simp only [Syn.subst_var]
  exact .eqRefl _

theorem scheduled_coefficient_canonical (q J s j : PTm k) :
    Γ ⊢[PRAAx] canonical (scheduledCoefficient q J s j) :=
  GaussianRationalFiniteSum.sum_canonical body _ _

theorem read_summand (p q a j n : PTm k) (e : Fin k → ℕ)
    (hq : Nat.Prime (termValue q e)) (hn : 0 < termValue n e) :
    readGaussian (summand p q a j n) e =
      (character (termValue q e) hq (termValue n e : ℕ) /
        ((termValue n e : ℂ)^(termValue a e)*((termValue j e).factorial : ℂ))) *
      (-(logObservation (termValue p e) (termValue n e) : ℂ))^(termValue j e) := by
  rw [summand,read_weighted_numerator _ p a j n e hn,read_classCode q n e hq]

/-- Exact ordinary reading of the original finite fold with quadratic numerators. -/
theorem read_coefficient (N p q a j : PTm k) (e : Fin k → ℕ)
    (hq : Nat.Prime (termValue q e)) :
    readGaussian (coefficient N p q a j) e =
      ∑ i ∈ Finset.range (termValue N e),
        (character (termValue q e) hq (i+1 : ℕ) /
          (((i+1 : ℕ) : ℂ)^(termValue a e)*((termValue j e).factorial : ℂ))) *
        (-(logObservation (termValue p e) (i+1) : ℂ))^(termValue j e) := by
  rw [coefficient,read_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [readGaussian_congr e (body_at (num i) p q a j),read_summand p q a j _ e hq
    (by rw [eval_succ,eval_numeral]; omega),eval_succ,eval_numeral]

/-- Interpret the scheduled application, keeping the actual computed cutoffs. -/
theorem read_scheduled (q J s j : PTm k) (e : Fin k → ℕ) (hq : Nat.Prime (termValue q e)) :
    let N := cutoff q J s
    let p := logStage N j s
    readGaussian (ConciseIPRA.PTm.app scheduledCoefficientF ![q,J,s,j]) e =
      ∑ i ∈ Finset.range (termValue N e),
        (character (termValue q e) hq (i+1 : ℕ) /
          (((i+1 : ℕ) : ℂ)^(QuarticTaylorApproximation.anchor (termValue J e))*
            ((termValue j e).factorial : ℂ))) *
        (-(logObservation (termValue p e) (i+1) : ℂ))^(termValue j e) := by
  dsimp only
  rw [readGaussian_congr e (scheduled_coefficient_at q J s j),scheduledCoefficient,
    read_coefficient _ _ _ _ _ e hq,eval_anchor]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticTaylorCoefficient
