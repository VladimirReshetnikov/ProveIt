import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingIntegralReading

/-!
# Integer forward expansion on the actual common coefficient horizon

An integer span relation between the original minor products supplies
the exact forward expansion of the compiled increasing fillings in the
compiled marked rows. Together with the integer right inverse, this
gives the entrywise equations checked by the integral certificate.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingForwardExpansion

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardArithmetic (eval_succ)
open StandardGaussian (readGaussian)
open TerminalDiagramRadix (diagramRadix diagramLabelCount diagram_labels_in)
open TerminalFillingDeterminantReading (fillingLabelsIn)
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingDiagramRows (diagramPolynomials increasingFillings)
open TerminalFillingIntegralReading
  (markingOver coefficientIntegers read_coefficient_integer diagram_integer_right_inverse)
open TerminalFillingPolynomialRows (coefficientTable commonHorizon)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalMarkedKronecker (specialize specialize_smul)

open scoped BigOperators

set_option autoImplicit false

variable {k : ℕ}

/-- Integer expansions of selected minor products transfer entry by entry to their coefficient rows. -/
theorem integer_expansion (F B b d r s H : PTm k) (e : Fin k → ℕ) {L : ℕ}
    (labelsF : ∀ i : Fin (termValue r e), fillingLabelsIn (entry F (num i.val)) d e L)
    (labelsB : ∀ i : Fin (termValue s e), fillingLabelsIn (entry B (num i.val)) d e L)
    (span : ∀ i : Fin (termValue r e), ∃ c : Fin (termValue s e) → ℤ,
      ∑ j, c j • markingOver ℤ (entry B (num j.val)) d e (labelsB j) =
        markingOver ℤ (entry F (num i.val)) d e (labelsF i)) :
    ∃ Z : Matrix (Fin (termValue r e)) (Fin (termValue s e)) ℤ,
      Z * coefficientIntegers B b d s H e labelsB = coefficientIntegers F b d r H e labelsF := by
  classical
  choose Z expansion using span
  refine ⟨Z, ?_⟩
  ext i j
  have coeff := congrArg (fun P : MvPolynomial (Fin L) ℤ =>
    (specialize (termValue b e) P).coeff j.val) (expansion i)
  simpa only [Matrix.mul_apply, coefficientIntegers, map_sum, specialize_smul,
    Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul] using coeff

private theorem increasing_labels_in (D d : PTm k) (e : Fin k → ℕ)
    (i : Fin (termValue (retainedFillingCount D d) e)) :
    fillingLabelsIn (entry (increasingPolynomials D d) (num i.val)) d e
      (termValue (diagramLabelCount D) e) :=
  diagram_labels_in D (increasingFillings D d) d (retainedFillingCount D d) e i

/-- The original increasing products are spanned over the integers by the original marked products. -/
def diagramIntegerSpan (D P d count : PTm k) (e : Fin k → ℕ) : Prop :=
  ∀ i : Fin (termValue (retainedFillingCount D d) e), ∃ c : Fin (termValue count e) → ℤ,
    ∑ j, c j • markingOver ℤ (entry (diagramPolynomials D P d count) (num j.val)) d e
        (diagram_labels_in D P d count e j) =
      markingOver ℤ (entry (increasingPolynomials D d) (num i.val)) d e
        (increasing_labels_in D d e i)

/-- The original marked minor products are independent over every commutative coefficient ring. -/
def diagramMarkingsIndependent (D P d count : PTm k) (e : Fin k → ℕ) : Prop :=
  ∀ (R : Type) [CommRing R], LinearIndependent R (fun i : Fin (termValue count e) =>
    markingOver R (entry (diagramPolynomials D P d count) (num i.val)) d e
      (diagram_labels_in D P d count e i))

/-- Read the integer inverse and forward expansion on the exact coefficient-table codes. -/
theorem read_integral_witness_matrices (F B b d r s H : PTm k) (e : Fin k → ℕ) {L : ℕ}
    (labelsF : ∀ i : Fin (termValue r e), fillingLabelsIn (entry F (num i.val)) d e L)
    (labelsB : ∀ i : Fin (termValue s e), fillingLabelsIn (entry B (num i.val)) d e L)
    (U : Matrix (Fin (termValue H e + 1)) (Fin (termValue s e)) ℤ)
    (Z : Matrix (Fin (termValue r e)) (Fin (termValue s e)) ℤ)
    (inverse : coefficientIntegers B b d s H e labelsB * U = 1)
    (expansion : Z * coefficientIntegers B b d s H e labelsB = coefficientIntegers F b d r H e labelsF) :
    let M := coefficientTable F b d r H
    let W := coefficientTable B b d s H
    let width := finCongr (eval_succ H e)
    (∀ i j : Fin (termValue s e),
      ∑ x : Fin (termValue (succ H) e),
        readGaussian (cell W (num i.val) (num x.val)) e * (U (width x) j : ℂ) =
        if i = j then 1 else 0) ∧
    (∀ (i : Fin (termValue r e)) (j : Fin (termValue (succ H) e)),
      ∑ x : Fin (termValue s e),
        (Z i x : ℂ) * readGaussian (cell W (num x.val) (num j.val)) e =
        readGaussian (cell M (num i.val) (num j.val)) e) := by
  classical
  let width := finCongr (eval_succ H e)
  let M := coefficientTable F b d r H
  let W := coefficientTable B b d s H
  let CI := coefficientIntegers F b d r H e labelsF
  let CB := coefficientIntegers B b d s H e labelsB
  change CB * U = 1 at inverse
  change Z * CB = CI at expansion
  have readW (i : Fin (termValue s e)) (j : Fin (termValue (succ H) e)) :
      readGaussian (cell W (num i.val) (num j.val)) e = (CB i (width j) : ℂ) :=
    read_coefficient_integer B b d s H e labelsB i (width j)
  have readM (i : Fin (termValue r e)) (j : Fin (termValue (succ H) e)) :
      readGaussian (cell M (num i.val) (num j.val)) e = (CI i (width j) : ℂ) :=
    read_coefficient_integer F b d r H e labelsF i (width j)
  constructor
  · intro i j
    change ∑ x, readGaussian (cell W (num i.val) (num x.val)) e * (U (width x) j : ℂ) =
      if i = j then 1 else 0
    simp only [readW]
    have h := congrArg (fun A : Matrix (Fin (termValue s e)) (Fin (termValue s e)) ℤ =>
      (A i j : ℂ)) inverse
    calc
      _ = ∑ x : Fin (termValue H e + 1), (CB i x : ℂ) * (U x j : ℂ) :=
        width.sum_comp (fun x => (CB i x : ℂ) * (U x j : ℂ))
      _ = _ := by
        simpa only [Matrix.mul_apply, Matrix.one_apply, Int.cast_sum, Int.cast_mul, Int.cast_ite,
          Int.cast_zero, Int.cast_one] using h
  · intro i j
    change ∑ x, (Z i x : ℂ) * readGaussian (cell W (num x.val) (num j.val)) e =
      readGaussian (cell M (num i.val) (num j.val)) e
    simp only [readW, readM]
    have h := congrArg (fun A : Matrix (Fin (termValue r e)) (Fin (termValue H e + 1)) ℤ =>
      (A i (width j) : ℂ)) expansion
    simpa only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul] using h

/-- At a fixed valuation, the source independence and span give both of the exact
equations for the two finite signed witnesses to the diagram certificate. -/
theorem diagram_integral_witness_equations (D P d count : PTm k) (e : Fin k → ℕ)
    (independent : diagramMarkingsIndependent D P d count e)
    (span : diagramIntegerSpan D P d count e) :
    let F := increasingPolynomials D d
    let B := diagramPolynomials D P d count
    let r := retainedFillingCount D d
    let b := diagramRadix D d
    let H := commonHorizon F B b d r count
    let M := coefficientTable F b d r H
    let W := coefficientTable B b d count H
    ∃ (U : Fin (termValue (succ H) e) → Fin (termValue count e) → ℤ)
      (Z : Fin (termValue r e) → Fin (termValue count e) → ℤ),
      (∀ i j, ∑ x, readGaussian (cell W (num i.val) (num x.val)) e * (U x j : ℂ) =
        if i = j then 1 else 0) ∧
      (∀ i (j : Fin (termValue (succ H) e)),
        ∑ x, (Z i x : ℂ) * readGaussian (cell W (num x.val) (num j.val)) e =
          readGaussian (cell M (num i.val) (num j.val)) e) := by
  let F := increasingPolynomials D d
  let B := diagramPolynomials D P d count
  let r := retainedFillingCount D d
  let b := diagramRadix D d
  let H := commonHorizon F B b d r count
  obtain ⟨U, inverse⟩ := diagram_integer_right_inverse D P d count e independent
  obtain ⟨Z, expansion⟩ := integer_expansion F B b d r count H e
    (increasing_labels_in D d e) (diagram_labels_in D P d count e) span
  refine ⟨fun x j => U (finCongr (eval_succ H e) x) j, Z, ?_⟩
  exact read_integral_witness_matrices F B b d r count H e
    (increasing_labels_in D d e) (diagram_labels_in D P d count e) U Z inverse expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingForwardExpansion
