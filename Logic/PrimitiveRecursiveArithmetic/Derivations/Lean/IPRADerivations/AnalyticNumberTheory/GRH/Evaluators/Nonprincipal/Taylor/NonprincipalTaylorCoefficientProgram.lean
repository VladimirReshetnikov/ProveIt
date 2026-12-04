import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorCoefficientReading

/-!
# Coefficient program for an arbitrary character value table

The input rows are Gaussian rational observations indexed by residues
modulo the original modulus. The same finite harmonic-logarithm fold
then works without a restriction on the order or modulus of the character.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorCoefficientProgram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr subst_entry)
open GaussianRationalHorner (ofGaussian qmul canonical)
open GaussianRationalReciprocal (power)
open GaussianRationalFiniteSum (sum)
open StandardArithmetic (eval_succ eval_rem eval_eq_single eval_zero)
open StandardGaussian (readGaussian readGaussian_congr readInteger readInteger_nat)
open StandardGaussianDistance (readGaussianInteger)
open StandardGaussianFiniteFolds (read_sum eval_numeral)
open ComplexPhaseReading (read_qmul)
open ComplexLogarithmRemainder (code re im)
open QuarticTaylorCoefficientProgram (anchor negativeLog logStage)
open QuarticTaylorCoefficientReading (eval_anchor logObservation read_weighted_numerator)
open scoped BigOperators

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def unitNumerator : PTm k := code (ZT.ofNat one) (ZT.ofNat zero)

private theorem read_unitNumerator (e : Fin k → ℕ) :
    readGaussianInteger (unitNumerator : PTm k) e = 1 := by
  have h := StandardGaussian.read_code (ZT.ofNat (one : PTm k)) (ZT.ofNat zero) e
  apply Complex.ext
  · change readInteger (re (unitNumerator : PTm k)) e = (1 : ℂ).re
    rw [unitNumerator,h.1,readInteger_nat,show termValue (one : PTm k) e = 1 from rfl]
    norm_num
  · change readInteger (im (unitNumerator : PTm k)) e = (1 : ℂ).im
    rw [unitNumerator,h.2,readInteger_nat,eval_zero]
    norm_num

def summand (C p q a j n : PTm k) : PTm k :=
  qmul (entry C (rem n q))
    (qmul (ofGaussian unitNumerator (pw n a*Products.fact j)) (power (negativeLog p n) j))

def data (C p q a j : PTm k) : PTm k := pairT C (pairT (pairT p q) (pairT a j))

def body : PTm 2 :=
  let x := sndT (var 1)
  let v := fstT x
  let w := sndT x
  summand (fstT (var 1)) (fstT v) (sndT v) (fstT w) (sndT w) (succ (var 0))

def coefficient (C N p q a j : PTm k) : PTm k := sum body N (data C p q a j)

/-- Whole-period length for one half of the requested coefficient error. -/
def cutoff (q J s : PTm k) : PTm k := q*((anchor J+one)*pw two (succ s))

/-- The required uniform accuracy of the rational table rows. -/
def valuePrecision (q J s j : PTm k) : PTm k :=
  let N := cutoff q J s
  s+two+GaussianRootSchedule.binaryLength (N*pw N j)

def scheduledCoefficient (C q J s j : PTm k) : PTm k :=
  let N := cutoff q J s
  coefficient C N (logStage N j s) q (anchor J) j

/-- Inputs are the rational table, modulus, height, precision and index. -/
def scheduledCoefficientF : PR 5 :=
  PTm.toPR (scheduledCoefficient (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)

ipra_subst unitNumerator [ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat]
ipra_subst summand [subst_entry,subst_unitNumerator,Products.fact,QuarticTaylorCoefficientProgram.subst_negativeLog]
ipra_subst data
ipra_subst coefficient [GaussianRationalFiniteSum.subst_sum]
ipra_subst cutoff [QuarticTaylorCoefficientProgram.subst_anchor]
ipra_subst valuePrecision [GaussianRootSchedule.subst_binaryLength]
ipra_subst scheduledCoefficient [QuarticTaylorCoefficientProgram.subst_logStage,QuarticTaylorCoefficientProgram.subst_anchor]

theorem body_at (i C p q a j : PTm k) : Γ ⊢[PRAAx]
    inst2 body i (data C p q a j) ≐ summand C p q a j (succ i) := by
  let v := pairT p q
  let w := pairT a j
  let x := pairT v w
  have hC : Γ ⊢[PRAAx] fstT (data C p q a j) ≐ C := fst_pair C x
  have hx : Γ ⊢[PRAAx] sndT (data C p q a j) ≐ x := snd_pair C x
  have hv := (congrFst hx).eqTrans (fst_pair v w)
  have hw := (congrSnd hx).eqTrans (snd_pair v w)
  simp only [inst2,body,subst_summand,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,ConciseIPRA.PTm.subst_succ]
  ipra_congr (summand (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hC,(congrFst hv).eqTrans (fst_pair p q),(congrSnd hv).eqTrans (snd_pair p q),
      (congrFst hw).eqTrans (fst_pair a j),(congrSnd hw).eqTrans (snd_pair a j),.eqRefl _]

theorem scheduled_coefficient_at (C q J s j : PTm k) : Γ ⊢[PRAAx]
    ConciseIPRA.PTm.app scheduledCoefficientF ![C,q,J,s,j] ≐ scheduledCoefficient C q J s j := by
  unfold scheduledCoefficientF
  refine (toPR_eq (Γ := Γ)
    (scheduledCoefficient (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) ![C,q,J,s,j]).eqTrans ?_
  rw [subst_scheduledCoefficient]
  simp only [Syn.subst_var]
  exact .eqRefl _

theorem scheduled_coefficient_canonical (C q J s j : PTm k) :
    Γ ⊢[PRAAx] canonical (scheduledCoefficient C q J s j) :=
  GaussianRationalFiniteSum.sum_canonical body _ _

/-- Exact reading of a numerator row multiplied by its harmonic Taylor weight. -/
theorem read_summand (C p q a j n : PTm k) (e : Fin k → ℕ) (hn : 0 < termValue n e) :
    readGaussian (summand C p q a j n) e =
      (readGaussian (entry C (rem n q)) e/
        ((termValue n e : ℂ)^(termValue a e)*((termValue j e).factorial : ℂ)))*
        (-(logObservation (termValue p e) (termValue n e) : ℂ))^(termValue j e) := by
  rw [summand,read_qmul,read_weighted_numerator _ p a j n e hn,read_unitNumerator]
  ring

theorem read_coefficient (C N p q a j : PTm k) (e : Fin k → ℕ) (hq : 0 < termValue q e) :
    readGaussian (coefficient C N p q a j) e =
      ∑ i ∈ Finset.range (termValue N e),
        (readGaussian (entry C (num ((i+1) % termValue q e))) e/
          (((i+1 : ℕ) : ℂ)^(termValue a e)*((termValue j e).factorial : ℂ)))*
        (-(logObservation (termValue p e) (i+1) : ℂ))^(termValue j e) := by
  rw [coefficient,read_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [readGaussian_congr e (body_at (num i) C p q a j),read_summand C p q a j _ e
    (by rw [eval_succ,eval_numeral]; omega),eval_succ,eval_numeral]
  let x := rem (succ (num i : PTm k)) q
  let y : PTm k := num ((i+1)%termValue q e)
  have hidx : termValue x e = termValue y e := by
    unfold x y
    rw [eval_rem _ _ _ hq,eval_succ,eval_numeral,eval_numeral]
  have obj : [x ≐ y] ⊢[PRAAx] entry C x ≐ entry C y := entry_congr (.eqRefl C) Prf.hyp0
  have hentry : readGaussian (entry C x) e = readGaussian (entry C y) e :=
    StandardGaussianFiniteFolds.read_eq_of_value_eq e (eval_eq_single (A := x ≐ y) e hidx obj)
  change (readGaussian (entry C x) e/_)*_ = (readGaussian (entry C y) e/_)*_
  rw [hentry]

/-- Exact reading of the scheduled rational fold before a character row error is supplied. -/
theorem read_scheduled (C q J s j : PTm k) (e : Fin k → ℕ) (hq : 0 < termValue q e) :
    let N := cutoff q J s
    let p := logStage N j s
    readGaussian (ConciseIPRA.PTm.app scheduledCoefficientF ![C,q,J,s,j]) e =
      ∑ i ∈ Finset.range (termValue N e),
        (readGaussian (entry C (num ((i+1) % termValue q e))) e/
          (((i+1 : ℕ) : ℂ)^(QuarticTaylorApproximation.anchor (termValue J e))*
            ((termValue j e).factorial : ℂ)))*
        (-(logObservation (termValue p e) (i+1) : ℂ))^(termValue j e) := by
  dsimp only
  rw [readGaussian_congr e (scheduled_coefficient_at C q J s j),scheduledCoefficient,
    read_coefficient _ _ _ _ _ _ e hq,eval_anchor]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorCoefficientProgram
