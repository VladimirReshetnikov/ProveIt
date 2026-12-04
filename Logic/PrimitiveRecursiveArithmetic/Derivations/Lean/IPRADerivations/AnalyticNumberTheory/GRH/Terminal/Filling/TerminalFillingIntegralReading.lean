import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardIntegralMatrixInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalDiagramRadix

/-!
# Integral inverse of the original marked coefficient table

Build the same minor products over the integers and compare their
specialized coefficients with the actual compiled table. Independence
of those minor products over every coefficient ring yields an
integer right inverse on the original common horizon.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingIntegralReading

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalFillingDeterminantReading
  (labelsIn fillingLabelsIn variableMatrix markingPolynomial read_marked_coefficient fillingReference_specialize)
open TerminalFillingLeibnizReading (read_filling_polynomial)
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingPolynomialProduct (fillingPolynomial)
open TerminalFillingPolynomialRows (coefficientTable commonHorizon)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalDiagramRadix (diagramRadix diagram_labels_in diagram_radix_gt_one marked_degree_budget)
open TerminalMarkedCoefficientBudget (markingDegreeBound common_horizon_covers)
open TerminalMarkedKronecker (specialize specialize_X specialize_monomial digitsBound linearIndependent_specialize)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral bufferPolynomial prefix_coefficient_outside)

open scoped BigOperators

set_option autoImplicit false

variable {k : ℕ}

private noncomputable def variableMatrixOver (R : Type) [CommRing R] (E m : PTm k) (e : Fin k → ℕ)
    {L : ℕ} (h : labelsIn E m e L) :
    Matrix (Fin (termValue m e)) (Fin (termValue m e)) (MvPolynomial (Fin L) R) :=
  fun i j => MvPolynomial.X ⟨termValue (cell E (num i.val) (num j.val)) e, h i j⟩

/-- Interpret the actual selected determinants over the requested coefficient ring. -/
noncomputable def markingOver (R : Type) [CommRing R] (F d : PTm k) (e : Fin k → ℕ)
    {L : ℕ} (labels : fillingLabelsIn F d e L) : MvPolynomial (Fin L) R :=
  ∏ i : Fin (termValue d e), (variableMatrixOver R
    (fstT (entry F (num i.val))) (sndT (entry F (num i.val))) e (labels i)).det

private theorem markingOver_complex (F d : PTm k) (e : Fin k → ℕ)
    {L : ℕ} (labels : fillingLabelsIn F d e L) :
    markingOver ℂ F d e labels = markingPolynomial F d e labels := rfl

private theorem map_markingOver {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (F d : PTm k) (e : Fin k → ℕ) {L : ℕ} (labels : fillingLabelsIn F d e L) :
    MvPolynomial.map f (markingOver R F d e labels) = markingOver S F d e labels := by
  classical
  unfold markingOver
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [RingHom.map_det]
  congr 1
  ext j l
  simp [variableMatrixOver]

private theorem map_specialize {R S : Type} [CommRing R] [CommRing S] {L : ℕ}
    (f : R →+* S) (b : ℕ) (P : MvPolynomial (Fin L) R) :
    (specialize b P).map f = specialize b (MvPolynomial.map f P) := by
  have commutes : (Polynomial.mapRingHom f).comp (specialize (N := L) b) =
      (specialize (N := L) b).comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C]
      simp only [MvPolynomial.C_apply, specialize_monomial, map_zero,
        Polynomial.coe_mapRingHom, Polynomial.map_monomial]
    · intro i
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, MvPolynomial.map_X,
        specialize_X, Polynomial.map_pow, Polynomial.map_X]
  exact DFunLike.congr_fun commutes P

private theorem cast_specialized_coefficient (R : Type) [CommRing R] (F d : PTm k)
    (e : Fin k → ℕ) {L : ℕ} (labels : fillingLabelsIn F d e L) (b j : ℕ) :
    ((specialize b (markingOver ℤ F d e labels)).coeff j : R) =
      (specialize b (markingOver R F d e labels)).coeff j := by
  change (Int.castRingHom R) _ = _
  rw [← Polynomial.coeff_map (Int.castRingHom R), map_specialize, map_markingOver]

private theorem marked_digits (R : Type) [CommRing R] (F d : PTm k) (e : Fin k → ℕ)
    {L b : ℕ} (labels : fillingLabelsIn F d e L) (hb : markingDegreeBound F d e < b) :
    digitsBound b (markingOver R F d e labels) := by
  classical
  have degree : (markingOver R F d e labels).totalDegree ≤ markingDegreeBound F d e := by
    unfold markingOver markingDegreeBound
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Matrix.det_apply]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro σ _
    refine (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
    have degX (j : Fin L) : (MvPolynomial.X j : MvPolynomial (Fin L) R).totalDegree ≤ 1 := by
      simpa [MvPolynomial.X, Finsupp.sum_single_index] using
        MvPolynomial.totalDegree_monomial_le (Finsupp.single j 1) (1 : R)
    calc
      _ ≤ ∑ _j : Fin (termValue (sndT (entry F (num i.val))) e), 1 :=
        Finset.sum_le_sum fun _ _ => degX _
      _ = _ := by simp
  intro v hv i
  exact _root_.lt_of_le_of_lt ((MvPolynomial.le_degreeOf_of_mem_support i hv).trans
    ((MvPolynomial.degreeOf_le_totalDegree _ _).trans degree)) hb

/-- The signed-integer coefficients of the selected minor products up to the given horizon. -/
noncomputable def coefficientIntegers (B b d s H : PTm k) (e : Fin k → ℕ) {L : ℕ}
    (labels : ∀ i : Fin (termValue s e), fillingLabelsIn (entry B (num i.val)) d e L) :
    Matrix (Fin (termValue s e)) (Fin (termValue H e + 1)) ℤ :=
  fun i j => (specialize (termValue b e) (markingOver ℤ (entry B (num i.val)) d e (labels i))).coeff j.val

theorem read_coefficient_integer (B b d s H : PTm k) (e : Fin k → ℕ) {L : ℕ}
    (labels : ∀ i : Fin (termValue s e), fillingLabelsIn (entry B (num i.val)) d e L)
    (i : Fin (termValue s e)) (j : Fin (termValue H e + 1)) :
    readGaussian (cell (coefficientTable B b d s H) (num i.val) (num j.val)) e =
      (coefficientIntegers B b d s H e labels i j : ℂ) := by
  unfold coefficientIntegers
  rw [cast_specialized_coefficient, markingOver_complex]
  simpa only [eval_numeral] using
    read_marked_coefficient B b d s H (num i.val) (num j.val) e (labels i)
      (by simpa only [eval_numeral] using i.isLt)
      (by simpa only [eval_numeral] using Nat.le_of_lt_succ j.isLt)

/-- The integral coefficients on the same horizon used by the object rank and coordinate tables. -/
noncomputable def markedIntegers (F B b d r s : PTm k) (e : Fin k → ℕ) {L : ℕ}
    (labels : ∀ i : Fin (termValue s e), fillingLabelsIn (entry B (num i.val)) d e L) :
    Matrix (Fin (termValue s e)) (Fin (termValue (commonHorizon F B b d r s) e + 1)) ℤ :=
  coefficientIntegers B b d s (commonHorizon F B b d r s) e labels

theorem read_marked_integer (F B b d r s : PTm k) (e : Fin k → ℕ) {L : ℕ}
    (labels : ∀ i : Fin (termValue s e), fillingLabelsIn (entry B (num i.val)) d e L)
    (i : Fin (termValue s e)) (j : Fin (termValue (commonHorizon F B b d r s) e + 1)) :
    readGaussian (cell (coefficientTable B b d s (commonHorizon F B b d r s))
      (num i.val) (num j.val)) e = (markedIntegers F B b d r s e labels i j : ℂ) :=
  read_coefficient_integer B b d s (commonHorizon F B b d r s) e labels i j

/-- Independence over all rings yields a signed-integer right inverse of the actual coefficient matrix. -/
theorem marked_integer_right_inverse (F B b d r s : PTm k) (e : Fin k → ℕ) {L : ℕ}
    (labels : ∀ i : Fin (termValue s e), fillingLabelsIn (entry B (num i.val)) d e L)
    (radix : 1 < termValue b e)
    (budget : ∀ i : Fin (termValue s e), markingDegreeBound (entry B (num i.val)) d e < termValue b e)
    (independent : ∀ (R : Type) [CommRing R], LinearIndependent R (fun i : Fin (termValue s e) =>
      markingOver R (entry B (num i.val)) d e (labels i))) :
    ∃ U : Matrix (Fin (termValue (commonHorizon F B b d r s) e + 1)) (Fin (termValue s e)) ℤ,
      markedIntegers F B b d r s e labels * U = 1 := by
  classical
  let H := commonHorizon F B b d r s
  let Q (R : Type) [CommRing R] (i : Fin (termValue s e)) : Polynomial R :=
    specialize (termValue b e) (markingOver R (entry B (num i.val)) d e (labels i))
  have outside (i : Fin (termValue s e)) (j : ℕ) (hj : termValue H e + 1 ≤ j) :
      (Q ℤ i).coeff j = 0 := by
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_zero]
    change ((specialize (termValue b e) (markingOver ℤ (entry B (num i.val)) d e
      (labels i))).coeff j : ℂ) = 0
    rw [cast_specialized_coefficient]
    change (Q ℂ i).coeff j = 0
    have ref : bufferPolynomial (fillingPolynomial (entry B (num i.val)) b d) e = Q ℂ i :=
      (read_filling_polynomial (entry B (num i.val)) b d e).trans
        (fillingReference_specialize (entry B (num i.val)) b d e (labels i))
    rw [← ref]
    exact prefix_coefficient_outside _ e _ j ((common_horizon_covers F B b d r s e i).trans hj)
  apply StandardIntegralMatrixInverse.exists_integer_right_inverse
  intro R _
  have hi : LinearIndependent R (Q R) :=
    linearIndependent_specialize radix (fun i => marked_digits R _ d e (labels i) (budget i)) (independent R)
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro c hc
  apply hi c
  ext j
  by_cases hj : j < termValue H e + 1
  · have entry_zero := congrFun hc ⟨j, hj⟩
    simpa only [markedIntegers, coefficientIntegers, Q, cast_specialized_coefficient, Finset.sum_apply, Pi.smul_apply,
      Polynomial.finsetSum_coeff, Polynomial.coeff_smul, Pi.zero_apply, Polynomial.coeff_zero] using entry_zero
  · have zero (i : Fin (termValue s e)) : (Q R i).coeff j = 0 := by
      change (specialize (termValue b e) (markingOver R (entry B (num i.val)) d e (labels i))).coeff j = 0
      rw [← cast_specialized_coefficient, outside i j (Nat.le_of_not_gt hj), Int.cast_zero]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, zero, smul_zero,
      Finset.sum_const_zero, Polynomial.coeff_zero]

/-- The source marking's independence over all rings gives an inverse at the computed diagram radix. -/
theorem diagram_integer_right_inverse (D P d count : PTm k) (e : Fin k → ℕ)
    (independent : ∀ (R : Type) [CommRing R], LinearIndependent R (fun i : Fin (termValue count e) =>
      markingOver R (entry (diagramPolynomials D P d count) (num i.val)) d e
        (diagram_labels_in D P d count e i))) :
    let F := increasingPolynomials D d
    let B := diagramPolynomials D P d count
    let r := retainedFillingCount D d
    let b := diagramRadix D d
    let H := commonHorizon F B b d r count
    ∃ U : Matrix (Fin (termValue H e + 1)) (Fin (termValue count e)) ℤ,
      markedIntegers F B b d r count e (diagram_labels_in D P d count e) * U = 1 :=
  marked_integer_right_inverse (increasingPolynomials D d) (diagramPolynomials D P d count)
    (diagramRadix D d) d (retainedFillingCount D d) count e (diagram_labels_in D P d count e)
    (diagram_radix_gt_one D d e) (marked_degree_budget D P d count e) independent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingIntegralReading
