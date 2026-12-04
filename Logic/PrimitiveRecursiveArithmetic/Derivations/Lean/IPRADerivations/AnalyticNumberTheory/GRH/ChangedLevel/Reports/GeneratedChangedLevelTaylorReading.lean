import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianEulerCorrectionReading
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelVertexPacket
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorComputedApproximation

/-!
# Standard error between the actual changed-level Taylor samples

The two scheduled arrays may have different Taylor centers and
precisions. Read each selected value at the same rational grid point.
The finite Euler product pays the difference between the two exact
regularized functions.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedChangedLevelTaylorReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardArithmetic
open StandardGaussian (readGaussian readGaussian_congr readInteger_nat)
open StandardGaussianFiniteFolds (read_eq_of_value_eq)
open StandardGaussianCoefficientError (read_rationalLE read_rationalLE_iff read_qsub)
open ComplexPhaseReading (read_qmul)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qnormSq qsub)
open QuadraticRightBoxGrid (centeredVertex normSquare read_centeredVertex read_normSquare read_normalize)
open PrincipalRightBoxGrid (vertex)
open QuarticTaylorApproximation (anchor innerRadius)
open GeneratedVertexNormSamples (values vertexValues values_zero values_succ principalValue nonprincipalValue)
open GeneratedExponentTables (block block_entry count)
open NonprincipalExponentCoefficient (TableMatches)
open InflatedReportBoxMargin (regularizedFactor)
open GaussianEulerCorrectionUnitSamples (unitCorrection)
open GaussianEulerCorrectionReading (unit_regularized_change_level_error)
open RationalIntegerNormalization (normalize)
open RationalArgmin (rationalLE)
open DirichletCharacter

variable {n : ℕ}

/-- The report coordinate common to both centered Taylor queries. -/
noncomputable def reportVertex (S H i j : PTm n) (a : Fin n → ℕ) : ℂ :=
  vertex (termValue S a) (termValue H a) (termValue i a) (termValue j a)

private theorem norm_unit_correction_le (Q Z : PTm n) (a : Fin n → ℕ) (hQ : 0 < termValue Q a) :
    ‖readGaussian (unitCorrection Q Z) a‖ ≤ termValue Q a := by
  have positive := (holds_le one Q a).2 (show termValue (one : PTm n) a ≤ termValue Q a from hQ)
  have model : naturalTerms.Holds
      (rationalLE (normSquare (unitCorrection Q Z)) (normalize (ZT.ofNat (Q * Q)) one)) a :=
    naturalTerms_sound (GaussianEulerCorrectionUnitSamples.unit_correction_cap (Γ := [le one Q])
      Q Z (Common.pos_of_one_le Prf.hyp0)) a (by simpa using positive)
  have cmp := read_rationalLE _ _ a model
  rw [read_normSquare, read_normalize _ _ _ (show 0 < termValue (one : PTm n) a from Nat.one_pos),
    readInteger_nat, eval_mul, Nat.cast_mul,
    show termValue (one : PTm n) a = 1 from rfl, Nat.cast_one, div_one] at cmp
  exact le_of_sq_le_sq (by simpa only [pow_two] using cmp) (Nat.cast_nonneg _)

private theorem packet_order_positive (q r : PTm n) (a : Fin n → ℕ) [NeZero (termValue q a)]
    (hr : termValue r a < termValue (count q) a) :
    0 < termValue (fstT (entry (block q) r)) a := by
  have live := (holds_lt _ _ a).2 hr
  have order := eval_eq_single a live
    ((congrFst (block_entry q r Prf.hyp0)).eqTrans (fst_pair _ _))
  have pos := Nat.pos_of_ne_zero (NeZero.ne (termValue q a))
  rw [order, RawExponentTableProgram.read_totientT q a pos]
  exact Nat.totient_pos.2 pos

/-- The actual retained Gaussian slot has the scheduled Taylor error
for its matching nonprincipal character at the common report vertex. -/
theorem nonprincipal_slot_error (q J k S H i j r : PTm n) (a : Fin n → ℕ) [NeZero (termValue q a)]
    (χ : DirichletCharacter ℂ (termValue q a)) (hc : χ ≠ 1)
    (hS : 0 < termValue S a) (hr : termValue r a < termValue (count q) a)
    (hm : let packet := entry (block q) r; TableMatches (sndT packet) q (fstT packet) a χ)
    (hdisk : ‖reportVertex S H i j a - (anchor (termValue J a) : ℂ)‖ ≤ innerRadius (termValue J a)) :
    ‖readGaussian (entry (vertexValues q J k S H i j) (succ r)) a -
      regularizedFactor χ (reportVertex S H i j a)‖ ≤ (1 / 2 : ℝ)^(termValue k a) := by
  let w := centeredVertex J S H i j
  let packet := entry (block q) r
  have eq := eval_eq_single a ((holds_lt r (count q) a).2 hr) (values_succ q J k w r Prf.hyp0)
  change ‖readGaussian (entry (values q J k w) (succ r)) a -
    regularizedFactor χ (reportVertex S H i j a)‖ ≤ _
  rw [read_eq_of_value_eq a eq, nonprincipalValue, NonprincipalExponentTaylorTable.read_scheduled]
  rw [show w = centeredVertex J S H i j from rfl, read_centeredVertex _ _ _ _ _ _ hS, sub_add_cancel]
  simpa only [reportVertex, regularizedFactor, if_neg hc] using
    NonprincipalExponentTaylorTable.computedApproximant_error
      (sndT packet) q (fstT packet) J k a χ hc (packet_order_positive q r a hr) hm hdisk

/-- The principal value uses slot zero and the pole-removed approximant. -/
theorem principal_slot_error (q J k S H i j : PTm n) (a : Fin n → ℕ) [NeZero (termValue q a)]
    (hS : 0 < termValue S a)
    (hdisk : ‖reportVertex S H i j a - (anchor (termValue J a) : ℂ)‖ ≤ innerRadius (termValue J a)) :
    ‖readGaussian (entry (vertexValues q J k S H i j) zero) a -
      regularizedFactor (1 : DirichletCharacter ℂ (termValue q a)) (reportVertex S H i j a)‖ ≤
        (1 / 2 : ℝ)^(termValue k a) := by
  rw [vertexValues, readGaussian_congr a (values_zero _ _ _ _), principalValue,
    PrincipalTaylorScheduledTable.read_scheduled_program, read_centeredVertex _ _ _ _ _ _ hS, sub_add_cancel]
  rw [regularizedFactor, if_pos (Eq.refl (1 : DirichletCharacter ℂ (termValue q a)))]
  exact PrincipalTaylorComputedApproximation.computedApproximant_error
    (termValue q a) (termValue J a) (termValue k a) hdisk

private theorem combine_errors (r t c R T : ℂ) {e₁ e₂ e₃ E : ℝ}
    (first : ‖r - R‖ ≤ e₁) (middle : ‖R - T * c‖ ≤ e₂)
    (last : ‖t - T‖ ≤ e₃) (cap : ‖c‖ ≤ E) :
    ‖r - t * c‖ ≤ e₁ + e₂ + e₃ * E := by
  calc
    _ = ‖((r - R) + (R - T * c)) + (T - t) * c‖ := by congr 1; ring
    _ ≤ (‖r - R‖ + ‖R - T * c‖) + ‖t - T‖ * ‖c‖ := by
      have lastProduct : ‖(T - t) * c‖ = ‖t - T‖ * ‖c‖ := by
        rw [norm_mul, norm_sub_rev T t]
      exact (norm_add_le _ _).trans (_root_.add_le_add (norm_add_le _ _) lastProduct.le)
    _ ≤ _ := _root_.add_le_add (_root_.add_le_add first middle)
      (mul_le_mul last cap (norm_nonneg c) ((norm_nonneg (t - T)).trans last))

/-- The computed changed-level rank supplies the inflated Horner value.
The error compares these two actual finite slots times the actual
unit-checked correction, all at the same report vertex. -/
theorem changed_nonprincipal_vertex_error (q Q J K k l S H i j r Z : PTm n) (a : Fin n → ℕ)
    [NeZero (termValue q a)] [NeZero (termValue Q a)]
    (χ : DirichletCharacter ℂ (termValue q a)) (hc : χ ≠ 1)
    (hdiv : termValue q a ∣ termValue Q a) (hS : 0 < termValue S a)
    (hr : termValue r a < termValue (count q) a)
    (hm : let packet := entry (block q) r; TableMatches (sndT packet) q (fstT packet) a χ)
    (hJ : ‖reportVertex S H i j a - (anchor (termValue J a) : ℂ)‖ ≤ innerRadius (termValue J a))
    (hK : ‖reportVertex S H i j a - (anchor (termValue K a) : ℂ)‖ ≤ innerRadius (termValue K a))
    (hz : (1 / 8 : ℝ) ≤ (reportVertex S H i j a).re) {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 16)
    (localErrors : ∀ p ∈ (termValue Q a).primeFactors,
      ‖readGaussian (entry Z (num p)) a -
        χ (p : ZMod (termValue q a)) * (p : ℂ)^(-reportVertex S H i j a)‖ ≤ ε) :
    ‖readGaussian (entry (vertexValues Q K l S H i j) (succ (ChangedLevelExponentPacket.changedIndex q Q r))) a -
      readGaussian (entry (vertexValues q J k S H i j) (succ r)) a *
        readGaussian (unitCorrection Q Z) a‖ ≤
      (1 / 2 : ℝ)^(termValue l a) +
        ‖regularizedFactor χ (reportVertex S H i j a)‖ *
          (((termValue Q a).primeFactors.card : ℝ) * ε * termValue Q a) +
        (1 / 2 : ℝ)^(termValue k a) * termValue Q a := by
  have target := ChangedLevelExponentPacket.changedIndex_matches q Q r a hdiv hr χ hc hm
  have hc' : changeLevel hdiv χ ≠ 1 := hc ∘ (changeLevel_eq_one_iff hdiv).mp
  exact combine_errors _ _ _ _ _
    (nonprincipal_slot_error Q K l S H i j _ a _ hc' hS target.1 target.2 hK)
    (unit_regularized_change_level_error χ Q Z a hdiv hz hε hsmall localErrors)
    (nonprincipal_slot_error q J k S H i j r a χ hc hS hr hm hJ)
    (norm_unit_correction_le Q Z a (Nat.pos_of_ne_zero (NeZero.ne _)))

/-- The corresponding comparison for slot zero at each level, with
both principal poles removed before applying the Euler correction. -/
theorem changed_principal_vertex_error (q Q J K k l S H i j Z : PTm n) (a : Fin n → ℕ)
    [NeZero (termValue q a)] [NeZero (termValue Q a)]
    (hdiv : termValue q a ∣ termValue Q a) (hS : 0 < termValue S a)
    (hJ : ‖reportVertex S H i j a - (anchor (termValue J a) : ℂ)‖ ≤ innerRadius (termValue J a))
    (hK : ‖reportVertex S H i j a - (anchor (termValue K a) : ℂ)‖ ≤ innerRadius (termValue K a))
    (hz : (1 / 8 : ℝ) ≤ (reportVertex S H i j a).re) {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 16)
    (localErrors : ∀ p ∈ (termValue Q a).primeFactors,
      ‖readGaussian (entry Z (num p)) a -
        (1 : DirichletCharacter ℂ (termValue q a)) (p : ZMod (termValue q a)) *
          (p : ℂ)^(-reportVertex S H i j a)‖ ≤ ε) :
    ‖readGaussian (entry (vertexValues Q K l S H i j) zero) a -
      readGaussian (entry (vertexValues q J k S H i j) zero) a *
        readGaussian (unitCorrection Q Z) a‖ ≤
      (1 / 2 : ℝ)^(termValue l a) +
        ‖regularizedFactor (1 : DirichletCharacter ℂ (termValue q a)) (reportVertex S H i j a)‖ *
          (((termValue Q a).primeFactors.card : ℝ) * ε * termValue Q a) +
        (1 / 2 : ℝ)^(termValue k a) * termValue Q a := by
  have middle := unit_regularized_change_level_error
    (1 : DirichletCharacter ℂ (termValue q a)) Q Z a hdiv hz hε hsmall localErrors
  rw [changeLevel_one] at middle
  exact combine_errors _ _ _ _ _
    (principal_slot_error Q K l S H i j a hS hK) middle
    (principal_slot_error q J k S H i j a hS hJ)
    (norm_unit_correction_le Q Z a (Nat.pos_of_ne_zero (NeZero.ne _)))

/-- Read the exact object formula used by the changed-level margin
receiver from its squared comparison at the natural valuation. -/
theorem squared_sample_error_guard (r t c U V : PTm n) (a : Fin n → ℕ)
    (hV : 0 < termValue V a)
    (budget : ‖readGaussian r a - readGaussian t a * readGaussian c a‖ ^ 2 ≤
      (termValue U a : ℝ) / termValue V a) :
    naturalTerms.Holds (rationalLE (qnormSq (qsub r (qmul t c))) (normalize (ZT.ofNat U) V)) a := by
  change naturalTerms.Holds (rationalLE (normSquare (qsub r (qmul t c))) (normalize (ZT.ofNat U) V)) a
  rw [read_rationalLE_iff, read_normSquare, read_qsub, read_qmul, read_normalize _ _ _ hV, readInteger_nat]
  exact budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedChangedLevelTaylorReading
