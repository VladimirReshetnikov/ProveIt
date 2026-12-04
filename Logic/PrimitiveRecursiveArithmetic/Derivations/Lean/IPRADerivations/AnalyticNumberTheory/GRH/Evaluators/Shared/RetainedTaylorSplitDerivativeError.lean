import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorDegreeBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorSplitValueError
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalHornerDerivative

/-!
# The original retained split clock pays its derivative error

The report disk is inside the integer disk of radius `anchor J`.
The existing coefficient error was budgeted at radius `anchor J + 1`,
which suffices for the derivative on the report disk.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorSplitDerivativeError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientL1 (coefficientNorm subCoefficients)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same)
open GaussianRationalHornerDerivative (derivativePrefix evaluate prefixF prefix_zero prefix_succ)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalVariableHornerBudget (denominator denominator_positive)
open GaussianPositiveRealArithmetic (numerator)
open GaussianRationalL1 (qL1)
open RationalArgmin (rationalLE rationalLE_congr)
open GaussianTaylorSplitCore
open GaussianTaylorSplitValueError (errorNumerator errorDenominator error_denominator_positive
  size_l1_cleared lead_budget_fraction)
open NonprincipalExponentTaylorSplit (source source_length)
open QuadraticTaylorSplit (horizon splitStage)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedTaylorDegreeBudget (blockSize innerNumerator)
open GeneratedExponentTables (block count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem derivative_l1_bound (C z L R A B : PTm n) (hL : Γ ⊢[PRAAx] length C ≐ L)
    (hB : Γ ⊢[PRAAx] le one B) (hC : Γ ⊢[PRAAx] rationalLE (coefficientNorm C) (fraction A B))
    (hz : Γ ⊢[PRAAx] bounded z R one) :
    Γ ⊢[PRAAx] bounded (evaluate C z) (pw (succ R) L*A) B := by
  have pay := size_l1_cleared C L (succ R) A B hL (Common.one_le_succ _) hB hC
  have room := GaussianRationalHornerDerivative.variation_le_larger_size (Γ := Γ) C R (length C)
  exact bounded_radius_mono _ _ _ _ _ (denominator_positive C) hB
    (le_trans (mul_le_mul_right B room) pay)
    (GaussianRationalHornerDerivative.prefix_bounded C R z (length C) hz (le_refl _))

/-- With one unit of disk room, the same coefficient L1 budget pays
for the exact derivative error against the actual successful split. -/
theorem buffer_derivative_error (S bound t z R : PTm n)
    (hlen : Γ ⊢[PRAAx] length S ≐ succ bound)
    (hs : Γ ⊢[PRAAx] status S bound ≐ one) (hz : Γ ⊢[PRAAx] bounded z R one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate S z) (evaluate (returnedPolynomial S bound t) z)
      (errorNumerator S bound (succ R)) (errorDenominator S bound t) := by
  let C := trim S bound
  let P := returnedPolynomial S bound t
  let d := degree S bound
  let Q := subCoefficients C P (succ d)
  have hden := error_denominator_positive (Γ := Γ) S bound t
  have hC : Γ ⊢[PRAAx] length C ≐ succ d := GaussianRationalPolynomialDegree.trimmed_length _ _
  have hP : Γ ⊢[PRAAx] length P ≐ succ d := (GaussianRationalCoefficientScaling.scaled_length _ _).eqTrans
    (returned_monic_length S bound t hs)
  have htrim := GaussianRationalHornerDerivative.trimmed_evaluation S bound z hlen hs
  refine .orE (zero_or_succ d) ?_ ?_
  · let Δ := (d ≐ zero) :: Γ
    have hd : Δ ⊢[PRAAx] d ≐ zero := Prf.hyp0
    have c := GaussianRationalHornerDerivative.evaluate_constant C z (hC.wk.eqTrans (congrSucc hd))
    have p := GaussianRationalHornerDerivative.evaluate_constant P z (hP.wk.eqTrans (congrSucc hd))
    have e := p.eqTrans (htrim.wk.eqSymm.eqTrans c).eqSymm
    exact distance_radius_mono_same hden.wk (zero_le _)
      (distance_congr (.eqRefl _) e.eqSymm (.eqRefl _) (.eqRefl _)
        (GaussianRationalPowerDifference.distance_refl_zero (evaluate S z) _ hden.wk))
  · let Δ := (d ≐ succ (pred d)) :: Γ
    have hd : Δ ⊢[PRAAx] le one d := Order.zero_lt_of_eq_succ Prf.hyp0
    have hsum : Δ ⊢[PRAAx] rationalLE (coefficientNorm Q)
        (fraction (numerator (qL1 (lead S bound))) (errorDenominator S bound t)) :=
      rationalLE_congr (.eqRefl _) (lead_budget_fraction S bound t)
        (QuarticTaylorSplitError.returned_coefficient_error_for S bound t hs.wk hd)
    have hb := derivative_l1_bound Q z (succ d) R _ _
      (GaussianRationalMonicCompanion.sub_length C P (succ d)) hden.wk hsum hz.wk
    have he := GaussianRationalHornerDerivative.difference_evaluation (Γ := Δ) C P (succ d) z hC.wk hP.wk
    exact bound_congr (he.eqTrans (GaussianRationalSyntheticDivision.qsub_congr htrim.wk (.eqRefl _)))
      (.eqRefl _) (.eqRefl _) hb

/-- On the actual inner report disk, the original scheduled source
and the original returned split have derivatives within `2^(-k-1)`. -/
theorem scheduled_derivative_error (q b J k z : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : let T := entry (block q) b
      Γ ⊢[PRAAx] NonprincipalExponentTaylorSplit.status (sndT T) q (fstT T) J k ≐ one)
    (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128)) :
    let T := entry (block q) b
    let S := source (sndT T) q (fstT T) J (succ k)
    let B := horizon q J (succ k)
    Γ ⊢[PRAAx] distanceBounded (evaluate S z)
      (evaluate (returnedPolynomial S B (splitStage q J k)) z) one (unit (succ k)) := by
  let T := entry (block q) b
  let S := source (sndT T) q (fstT T) J (succ k)
  let B := horizon q J (succ k)
  let t := splitStage q J k
  have htag : Γ ⊢[PRAAx] status S B ≐ one := (returned_status S B t).eqSymm.eqTrans hs
  have cap : Γ ⊢[PRAAx] le (innerNumerator J*one) (anchor J*num 128) :=
    le_congr (Common.mul_one_right _).eqSymm ((congrMul (pw_numeral 2 7) (.eqRefl _)).eqTrans (mul_comm _ _))
      (Common.monus_le_self (blockSize J) two)
  have disk : Γ ⊢[PRAAx] bounded z (anchor J) one :=
    bounded_radius_mono _ _ _ _ _ (Common.one_le_succ (num 127)) (le_refl one) cap hz
  exact distance_radius_mono _ _ _ _ _ _ (error_denominator_positive S B t) (unit_positive (succ k))
    (RetainedTaylorSplitValueError.scheduled_budget q b J k hq hb hs)
    (buffer_derivative_error S B t z (anchor J) (source_length _ _ _ _ _) htag disk)

theorem actual_retained_split_derivative_error_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (let T := entry (block (var 0)) (var 1)
     let S := source (sndT T) (var 0) (fstT T) (var 2) (succ (var 3))
     let B := horizon (var 0) (var 2) (succ (var 3))
     ((var 0 ≐ succ (pred (var 0))) ⋏ lt (var 1) (count (var 0)) ⋏
      NonprincipalExponentTaylorSplit.status (sndT T) (var 0) (fstT T) (var 2) (var 3) ≐ one ⋏
      bounded (var 4) (innerNumerator (var 2)) (num 128)) ⟶
     distanceBounded (evaluate S (var 4))
       (evaluate (returnedPolynomial S B (splitStage (var 0) (var 2) (var 3))) (var 4))
       one (unit (succ (var 3)))) :=
  closeUniv 5 (.impI (scheduled_derivative_error _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂))

open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open StandardGaussian (readGaussian readGaussian_congr)
open StandardGaussianFiniteFolds (bufferPolynomial polynomialPrefix read_app_congr read_horner eval_numeral read_qzero)
open ComplexPhaseReading (read_qadd read_qmul)

/-- The literal derivative recurrence reads as the usual derivative
of the original descending-coefficient polynomial. -/
theorem read_derivative_prefix (C z k : PTm n) (e : Fin n → ℕ) :
    readGaussian (derivativePrefix C z k) e =
      (polynomialPrefix C e (termValue k e)).derivative.eval (readGaussian z e) := by
  have numeral (j : ℕ) : readGaussian (derivativePrefix C z (num j)) e =
      (polynomialPrefix C e j).derivative.eval (readGaussian z e) := by
    induction j with
    | zero =>
      rw [num, readGaussian_congr e (prefix_zero C z), read_qzero,
        polynomialPrefix, Polynomial.derivative_zero, Polynomial.eval_zero]
    | succ j ih =>
      rw [num, readGaussian_congr e (prefix_succ C z (num j)), read_qadd, read_qmul, ih,
        read_horner, eval_numeral, polynomialPrefix, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_X, Polynomial.derivative_C, _root_.mul_one, _root_.add_zero,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  refine (read_app_congr e prefixF ![k,C,z] ![num (termValue k e),C,z] ?_).trans
    (numeral (termValue k e))
  intro i
  fin_cases i
  · exact (eval_numeral _ e).symm
  · rfl
  · rfl

theorem read_derivative (C z : PTm n) (e : Fin n → ℕ) :
    readGaussian (evaluate C z) e = (bufferPolynomial C e).derivative.eval (readGaussian z e) :=
  read_derivative_prefix C z (length C) e

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorSplitDerivativeError
