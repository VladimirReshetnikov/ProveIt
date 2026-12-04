import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianFiniteFolds
import IPRADerivations.Analysis.RationalArithmetic.Representations.GaussianRationalValueEquality

/-!
# Exact zero tests for coded Gaussian rationals in the standard model

The standard complex value detects equality of canonical recodings.
This also reads the nonzero coordinate in an object-language null
vector certificate.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardGaussianValueEquality

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic (eval_add holds_le)
open StandardGaussian (readGaussian readInteger readGaussian_represented)
open StandardGaussianFiniteFolds (read_eq_of_value_eq read_qzero)
open ComplexPhaseReading (read_qadd)
open ComplexLogarithmRemainder (re im)
open GaussianRationalHorner (qzero)
open GaussianTranslatedNonconstant (recode recode_eq)
open GaussianRationalValueEquality (commonDen leftValue rightValue valueEqual common_den_positive
  common_left_represents common_right_represents recode_equal_of_equal_values)

open scoped Fm

variable {k : ℕ}

theorem read_recode (q : PTm k) (e : Fin k → ℕ) : readGaussian (recode q) e = readGaussian q e := by
  rw [recode, read_qadd, read_qzero, _root_.zero_add]

private theorem holds_integer_eq (u v : ZT k) (e : Fin k → ℕ)
    (h : readInteger u e = readInteger v e) : naturalTerms.Holds (ZT.eq u v) e := by
  change termValue (u.pos + v.neg) e = termValue (v.pos + u.neg) e
  simp only [eval_add]
  simp only [readInteger] at h
  have exact : (termValue u.pos e : ℝ) + termValue v.neg e =
      (termValue v.pos e : ℝ) + termValue u.neg e := by linarith only [h]
  exact_mod_cast exact

private theorem values_hold (q r : PTm k) (e : Fin k → ℕ)
    (h : readGaussian q e = readGaussian r e) : naturalTerms.Holds (valueEqual q r) e := by
  let D := commonDen q r
  let l := leftValue q r
  let u := rightValue q r
  have hp : 0 < termValue D e :=
    (holds_le _ _ e).1 (naturalTerms_sound (common_den_positive (Γ := []) q r) e (by simp))
  have nz : (termValue D e : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have lEq := readGaussian_represented q l D e (common_left_represents q r) hp
  have rEq := readGaussian_represented r u D e (common_right_represents q r) hp
  have hr : readInteger (re l) e / (termValue D e : ℝ) =
      readInteger (re u) e / (termValue D e : ℝ) := congrArg Complex.re (lEq.symm.trans (h.trans rEq))
  have hi : readInteger (im l) e / (termValue D e : ℝ) =
      readInteger (im u) e / (termValue D e : ℝ) := congrArg Complex.im (lEq.symm.trans (h.trans rEq))
  exact ⟨holds_integer_eq _ _ e ((div_left_inj' nz).mp hr),
    holds_integer_eq _ _ e ((div_left_inj' nz).mp hi)⟩

private theorem sound_eq_imp {A : Fm PTm k} {s t : PTm k} (e : Fin k → ℕ)
    (h : ([] : List (Fm PTm k)) ⊢[PRAAx] A ⟶ s ≐ t) :
    naturalTerms.Holds A e → termValue s e = termValue t e :=
  naturalTerms_sound h e (by simp)

theorem read_eq_iff_recode (q r : PTm k) (e : Fin k → ℕ) :
    readGaussian q e = readGaussian r e ↔ termValue (recode q) e = termValue (recode r) e := by
  constructor
  · intro h
    have codeEq : ([] : List (Fm PTm k)) ⊢[PRAAx] valueEqual q r ⟶ recode q ≐ recode r :=
      .impI (recode_equal_of_equal_values q r Prf.hyp0)
    exact sound_eq_imp e codeEq (values_hold q r e h)
  · intro h
    exact (read_recode q e).symm.trans ((read_eq_of_value_eq e h).trans (read_recode r e))

set_option maxHeartbeats 400000 in
theorem read_zero_iff_recode (q : PTm k) (e : Fin k → ℕ) :
    readGaussian q e = 0 ↔ termValue (recode q) e = termValue (qzero : PTm k) e := by
  have zeroCode : termValue (recode (qzero : PTm k)) e = termValue (qzero : PTm k) e :=
    StandardArithmetic.eval_eq e (recode_eq (qzero : PTm k) GaussianRationalSyntheticDivision.qzero_canonical)
  constructor
  · intro h
    exact ((read_eq_iff_recode q qzero e).1 (h.trans (read_qzero e).symm)).trans zeroCode
  · intro h
    exact ((read_eq_iff_recode q qzero e).2 (h.trans zeroCode.symm)).trans (read_qzero e)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardGaussianValueEquality
