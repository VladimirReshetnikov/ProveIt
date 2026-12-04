import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardEuclideanReading
import IPRADerivations.AnalyticNumberTheory.Sieve.QuadraticForms.SievePairSum
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalDirichletCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorCoefficientReading

/-!
# Literal principal Taylor coefficient evaluator

A bounded Dirichlet head reads the coprimality indicator at each index.
The actual regularized coefficient combines this finite head and its
preceding coefficient with exact Gaussian-rational arithmetic.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCoefficientProgram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open GaussianRationalHorner (ofGaussian qadd qmul canonical)
open GaussianRationalReciprocal (power)
open GaussianRationalFiniteSum (sum)
open StandardArithmetic (eval_mul eval_succ eval_monus eval_zero)
open StandardGaussian (readGaussian readGaussian_congr)
open StandardGaussianFiniteFolds (read_sum eval_numeral)
open StandardEuclideanReading (eval_eqb eval_gcd)
open StandardGaussian (readInteger readInteger_nat)
open StandardGaussianDistance (readGaussianInteger)
open ComplexLogarithmRemainder (code re im)
open StandardGaussianFiniteFolds (naturalPoint read_naturalPoint)
open ComplexPhaseReading (read_qadd read_qmul)
open DirichletCharacter
open QuarticTaylorCoefficientProgram (anchor negativeLog logStage)
open QuarticTaylorCoefficientReading (eval_anchor logObservation read_weighted_numerator)
open scoped BigOperators

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem eval_one (e : Fin k → ℕ) : termValue (one : PTm k) e = 1 := rfl

/-- The principal numerator is one exactly on the reduced residue classes. -/
def classCode (q n : PTm k) : PTm k := code (ZT.ofNat (eqb (gcd n q) one)) (ZT.ofNat zero)

theorem subst_classCode {m : ℕ} (σ : Fin k → PTm m) (q n : PTm k) :
    Syn.subst σ (classCode q n) = classCode (Syn.subst σ q) (Syn.subst σ n) := by
  simp only [classCode,ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat,subst_eqb,
    LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum.subst_gcd',ConciseIPRA.PTm.subst_zero,
    ConciseIPRA.PTm.subst_succ]

theorem read_classCode (q n : PTm k) (e : Fin k → ℕ) (hq : 0 < termValue q e) :
    readGaussianInteger (classCode q n) e =
      (1 : DirichletCharacter ℂ (termValue q e)) (termValue n e : ℕ) := by
  have hc := StandardGaussian.read_code (ZT.ofNat (eqb (gcd n q) one)) (ZT.ofNat zero) e
  have hunit : Nat.gcd (termValue n e) (termValue q e) = 1 ↔
      IsUnit ((termValue n e : ℕ) : ZMod (termValue q e)) :=
    (ZMod.isUnit_iff_coprime _ _).symm
  have hclass : termValue (eqb (gcd n q) one) e =
      if Nat.gcd (termValue n e) (termValue q e) = 1 then 1 else 0 := by
    rw [eval_eqb,eval_gcd _ _ _ hq,eval_one]
  have hread : readGaussianInteger (classCode q n) e =
      (termValue (eqb (gcd n q) one) e : ℂ) := by
    apply Complex.ext
    · change readInteger (re (classCode q n)) e = _
      rw [classCode,hc.1,readInteger_nat,Complex.natCast_re]
    · change readInteger (im (classCode q n)) e = _
      rw [classCode,hc.2,readInteger_nat,eval_zero,Complex.natCast_im]
      norm_num
  rw [hread,hclass]
  split
  · rename_i h
    rw [Nat.cast_one,MulChar.one_apply (hunit.mp h)]
  · rename_i h
    rw [Nat.cast_zero,MulChar.map_nonunit _ (fun hu => h (hunit.mpr hu))]

/-- The retained contribution of one positive index. -/
def summand (p q a j n : PTm k) : PTm k :=
  qmul (ofGaussian (classCode q n) (pw n a*Products.fact j)) (power (negativeLog p n) j)

def data (p q a j : PTm k) : PTm k := pairT (pairT p q) (pairT a j)

def body : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  summand (fstT x) (sndT x) (fstT y) (sndT y) (succ (var 0))

def coefficient (N p q a j : PTm k) : PTm k := sum body N (data p q a j)

/-- One cutoff pays for the tail of the regularized head coefficients. -/
def cutoff (J s : PTm k) : PTm k := (anchor J+two)*pw two (succ s)

/-- Additional bits pay the coefficient multiplication by the anchor. -/
def headStage (J s : PTm k) : PTm k := s+GaussianRootSchedule.binaryLength (anchor J)

def headApprox (q J s j : PTm k) : PTm k :=
  let N := cutoff J s
  let p := logStage N j (headStage J s)
  coefficient N p q (anchor J) j

def scheduledCoefficient (q J s j : PTm k) : PTm k :=
  qadd (qmul (naturalPoint (monus (anchor J) one)) (headApprox q J s j))
    (qmul (naturalPoint (monus one (eqb j zero))) (headApprox q J s (monus j one)))

/-- The four inputs are the positive modulus, height, precision, and coefficient index. -/
def scheduledCoefficientF : PR 4 :=
  PTm.toPR (scheduledCoefficient (var 0) (var 1) (var 2) (var 3) : PTm 4)

ipra_subst summand [subst_classCode,Products.fact,QuarticTaylorCoefficientProgram.subst_negativeLog]
ipra_subst data
ipra_subst coefficient [GaussianRationalFiniteSum.subst_sum]
ipra_subst cutoff [QuarticTaylorCoefficientProgram.subst_anchor]
ipra_subst headStage [QuarticTaylorCoefficientProgram.subst_anchor, GaussianRootSchedule.subst_binaryLength]
ipra_subst headApprox [QuarticTaylorCoefficientProgram.subst_logStage, QuarticTaylorCoefficientProgram.subst_anchor]
ipra_subst naturalPoint [ComplexLogarithmRemainder.subst_code, ZT.subst, ZT.ofNat]
ipra_subst scheduledCoefficient [QuarticTaylorCoefficientProgram.subst_anchor, subst_eqb]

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
  GaussianRationalHorner.qadd_canonical _ _

theorem read_summand (p q a j n : PTm k) (e : Fin k → ℕ)
    (hq : 0 < termValue q e) (hn : 0 < termValue n e) :
    readGaussian (summand p q a j n) e =
      ((1 : DirichletCharacter ℂ (termValue q e)) (termValue n e : ℕ) /
        ((termValue n e : ℂ)^(termValue a e)*((termValue j e).factorial : ℂ))) *
      (-(logObservation (termValue p e) (termValue n e) : ℂ))^(termValue j e) := by
  rw [summand,read_weighted_numerator _ p a j n e hn,read_classCode q n e hq]

/-- Exact ordinary reading of the original finite fold with quadratic numerators. -/
theorem read_coefficient (N p q a j : PTm k) (e : Fin k → ℕ)
    (hq : 0 < termValue q e) :
    readGaussian (coefficient N p q a j) e =
      ∑ i ∈ Finset.range (termValue N e),
        ((1 : DirichletCharacter ℂ (termValue q e)) (i+1 : ℕ) /
          (((i+1 : ℕ) : ℂ)^(termValue a e)*((termValue j e).factorial : ℂ))) *
        (-(logObservation (termValue p e) (i+1) : ℂ))^(termValue j e) := by
  rw [coefficient,read_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [readGaussian_congr e (body_at (num i) p q a j),read_summand p q a j _ e hq
    (by rw [eval_succ,eval_numeral]; omega),eval_succ,eval_numeral]

/-- Interpret the finite harmonic head before the exact affine combination. -/
theorem read_headApprox (q J s j : PTm k) (e : Fin k → ℕ) (hq : 0 < termValue q e) :
    let N := cutoff J s
    let p := logStage N j (headStage J s)
    readGaussian (headApprox q J s j) e =
      ∑ i ∈ Finset.range (termValue N e),
        ((1 : DirichletCharacter ℂ (termValue q e)) (i+1 : ℕ) /
          (((i+1 : ℕ) : ℂ)^(QuarticTaylorApproximation.anchor (termValue J e))*
            ((termValue j e).factorial : ℂ))) *
        (-(logObservation (termValue p e) (i+1) : ℂ))^(termValue j e) := by
  dsimp only
  rw [headApprox,read_coefficient _ _ _ _ _ e hq,eval_anchor]

/-- Exact reading of the diagonal and the optional one-place shift. -/
theorem read_scheduled (q J s j : PTm k) (e : Fin k → ℕ) :
    readGaussian (ConciseIPRA.PTm.app scheduledCoefficientF ![q,J,s,j]) e =
      ((QuarticTaylorApproximation.anchor (termValue J e) : ℂ)-1)*readGaussian (headApprox q J s j) e+
        if termValue j e = 0 then 0 else readGaussian (headApprox q J s (monus j one)) e := by
  have ha : 1 ≤ QuarticTaylorApproximation.anchor (termValue J e) := by
    unfold QuarticTaylorApproximation.anchor
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [readGaussian_congr e (scheduled_coefficient_at q J s j),scheduledCoefficient,read_qadd,read_qmul,
    read_qmul,read_naturalPoint,read_naturalPoint,eval_monus,eval_monus,eval_anchor,eval_eqb,eval_one,
    eval_zero,Nat.cast_sub ha]
  split <;> simp_all

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCoefficientProgram
