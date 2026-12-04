import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterGrowingWeightName
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticTableReading

/-! # Exact standard-model reading of the literal raw character fold -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterStandardReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open StandardArithmetic (eval_rem eval_succ eval_pw eval_two eval_eq_single holds_le)
open StandardGaussian (readGaussian readGaussian_congr read_code readInteger_nat)
open StandardGaussianFiniteFolds (read_sum read_eq_of_value_eq eval_numeral)
open StandardGaussianDistance (readGaussianInteger read_represented_div)
open ComplexPhaseReading (read_qmul)
open ComplexQuarticTableReading (readPhase_terms read_integer_scale eval_weight roundedWeight observedPhase roundedPrefix)
open ComplexQuarticVariation (weight weightedPhase)
open CorrectedCharacterScheduledTail (rawFiniteValue tableData body_at)
open NonprincipalExponentCoefficient (valueTable)
open GaussianCoefficientNameBounds (unit unit_positive)
open ComplexLogarithmRemainder (code oneCode scale)
open scoped BigOperators

variable {n : ℕ}

private theorem read_oneCode (e : Fin n → ℕ) : readGaussianInteger (oneCode : PTm n) e = 1 := by
  have h := read_code (ZT.ofNat (one : PTm n)) (ZT.ofNat zero) e
  apply Complex.ext
  · have hR := h.1
    rw [readInteger_nat] at hR
    simpa only [readGaussianInteger,oneCode,show termValue (one : PTm n) e = 1 from rfl,
      Nat.cast_one,Complex.one_re] using hR
  · have hI := h.2
    rw [readInteger_nat] at hI
    simpa only [readGaussianInteger,oneCode,show termValue (zero : PTm n) e = 0 from rfl,
      Nat.cast_zero,Complex.one_im] using hI

/-- Exact reading of the literal normalized integer weight. -/
theorem read_weight (K a b i : PTm n) (e : Fin n → ℕ) :
    readGaussian (weight K a b i) e =
      (roundedWeight (termValue K e) (termValue a e) (termValue b e) (termValue i e) : ℂ) := by
  let z := scale (rootWeight K a b i) oneCode
  have h : ([] : List (Fm PTm n)) ⊢[PRAAx] le one (unit K) := unit_positive K
  have hp := (holds_le one (unit K) e).1 (naturalTerms_sound h e (by simp))
  change readGaussian (GaussianRationalHorner.ofGaussian z (unit K)) e = _
  rw [read_represented_div _ z _ e (GaussianRationalHorner.ofGaussian_represents _ _ h) hp]
  rw [show z = scale (rootWeight K a b i) oneCode from rfl, read_integer_scale, read_oneCode,
    eval_weight, unit, eval_pw, eval_two]
  push_cast [roundedWeight]
  ring

/-- The standard table lookup follows the same numerical residue as the
original program. The row index is zero-based and the summand is at i+1. -/
theorem read_row (T q K p a b tpos tneg den : PTm n) (i : ℕ) (e : Fin n → ℕ) (hq : 0 < termValue q e) :
    readGaussian (inst2 CorrectedCharacterWeightedTail.body (num i) (tableData T q K p a b tpos tneg den)) e =
      readGaussian (entry T (num ((i+1) % termValue q e))) e *
        (roundedWeight (termValue K e) (termValue a e) (termValue b e) (i+1) : ℂ) *
        observedPhase (termValue p e) (i+1) (termValue tpos e) (termValue tneg e) (termValue den e) := by
  let x := rem (succ (num i : PTm n)) q
  let y : PTm n := num ((i+1)%termValue q e)
  have hi : termValue x e = termValue y e := by
    unfold x y
    rw [eval_rem _ _ _ hq, eval_succ, eval_numeral, eval_numeral]
  have he : [x ≐ y] ⊢[PRAAx] entry T x ≐ entry T y :=
    Foundations.SequenceComposition.entry_congr (.eqRefl T) Prf.hyp0
  have eT : readGaussian (entry T x) e = readGaussian (entry T y) e :=
    read_eq_of_value_eq e (eval_eq_single (A := x ≐ y) e hi he)
  rw [readGaussian_congr e (body_at T q K p a b tpos tneg den (num i)), read_qmul, weightedPhase,
    read_qmul, read_weight, readPhase_terms, eval_succ, eval_numeral]
  change readGaussian (entry T x) e * (_ * _) = readGaussian (entry T y) e * _ * _
  rw [eT, _root_.mul_assoc]

/-- Exact finite sum for the untouched raw evaluator, including its
literal sampled character rows, rational weights and phase observations. -/
theorem read_rawFiniteValue (N C q h c K p a b tpos tneg den : PTm n)
    (e : Fin n → ℕ) (hq : 0 < termValue q e) :
    readGaussian (rawFiniteValue N C q h c K p a b tpos tneg den) e =
      roundedPrefix (fun i => readGaussian (entry (valueTable C q h c) (num (i % termValue q e))) e)
        (termValue N e) (termValue K e) (termValue p e) (termValue a e) (termValue b e)
        (termValue tpos e) (termValue tneg e) (termValue den e) := by
  rw [rawFiniteValue, read_sum, roundedPrefix]
  exact Finset.sum_congr rfl fun i _ => read_row (valueTable C q h c) q K p a b tpos tneg den i e hq

/-- Evaluation of the compiled growing-weight name reads back to its
original raw sample with the explicit schedule. -/
theorem read_name_sample (s q ordinal a b tpos tneg den R : PTm n) (e : Fin n → ℕ) :
    readGaussian (ap2 RawCharacterGrowingWeightName.nameF s
      (RawCharacterGrowingWeightName.data q ordinal a b tpos tneg den R)) e =
      readGaussian (RawCharacterGrowingWeightName.sample s q ordinal a b tpos tneg den R) e :=
  readGaussian_congr e (RawCharacterGrowingWeightName.sample_at s q ordinal a b tpos tneg den R)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterStandardReading
