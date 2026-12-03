import IPRADerivations.AnalyticNumberTheory.GRH.TerminalFillingMarkingReading
import IPRADerivations.AnalyticNumberTheory.GRH.TerminalFillingIntegralReading

/-!
# Read the compiled minor products in a designated variable array
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingMarkingReading

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalDiagramRadix (diagramLabelCount diagram_labels_in)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingDeterminantReading (fillingLabelsIn)
open TerminalFillingIntegralReading (markingOver)
open TerminalFillingProductAction (height)

open scoped BigOperators

set_option autoImplicit false

variable {k : ℕ}

/-- The product of minors of a filling in a designated variable array. -/
noncomputable def fillingProduct {σ : Type} (R : Type) [CommRing R]
    (D d : PTm k) (e : Fin k → ℕ)
    (variableAt : (j : Columns d e) → Rows D d e j → Height D d e j → σ)
    (A : Filling D d e) : MvPolynomial σ R :=
  ∏ j : Columns d e,
    Matrix.det (Matrix.of fun r c => MvPolynomial.X (R := R) (variableAt j (A j r) c))

private theorem variable_det_eq {a b : ℕ} {σ : Type} (R : Type) [CommRing R]
    (E : Fin a ≃ Fin b) (v : Fin a → Fin a → σ) (w : Fin b → Fin b → σ)
    (h : ∀ r c, v r c = w (E r) (E c)) :
    Matrix.det (Matrix.of fun r c => MvPolynomial.X (R := R) (v r c)) =
      Matrix.det (Matrix.of fun r c => MvPolynomial.X (R := R) (w r c)) := by
  let M : Matrix (Fin b) (Fin b) (MvPolynomial σ R) :=
    Matrix.of fun r c => MvPolynomial.X (w r c)
  have eq : (Matrix.of fun r c => MvPolynomial.X (R := R) (v r c)) = M.submatrix E E :=
    Matrix.ext fun r c => congrArg MvPolynomial.X (h r c)
  exact (congrArg Matrix.det eq).trans (Matrix.det_submatrix_equiv_self E M)

set_option maxHeartbeats 350000 in
private theorem markingOver_eq_from_cells (R : Type) [CommRing R] (F d : PTm k)
    (e : Fin k → ℕ) {L : ℕ} (labels : fillingLabelsIn F d e L)
    (h : Columns d e → ℕ) (v : (j : Columns d e) → Fin (h j) → Fin (h j) → Fin L)
    (hh : ∀ j : Columns d e, termValue (sndT (entry F (num j.val))) e = h j)
    (hv : ∀ (j : Columns d e) (r c : Fin (termValue (sndT (entry F (num j.val))) e)),
      termValue (cell (fstT (entry F (num j.val))) (num r.val) (num c.val)) e =
        (v j (r.cast (hh j)) (c.cast (hh j))).val) :
    markingOver R F d e labels =
      ∏ j : Columns d e, Matrix.det (Matrix.of fun r c => MvPolynomial.X (R := R) (v j r c)) := by
  classical
  unfold markingOver
  apply Finset.prod_congr rfl
  intro j _
  let E := finCongr (hh j)
  let u (r c : Fin (termValue (sndT (entry F (num j.val))) e)) : Fin L :=
    ⟨termValue (cell (fstT (entry F (num j.val))) (num r.val) (num c.val)) e, labels j r c⟩
  exact variable_det_eq R E u (v j) fun r c => Fin.ext (hv j r c)

private theorem termValue_cell_fin_cast {n m : ℕ} (F : PTm k) (e : Fin k → ℕ)
    (h : n = m) (r c : Fin n) :
    termValue (cell F (num (r.cast h).val) (num (c.cast h).val)) e =
      termValue (cell F (num r.val) (num c.val)) e := by
  cases h
  rfl

set_option maxHeartbeats 350000 in
/-- The selected labels read by the compiler are exactly those of the designated array. -/
theorem read_marked_product (R : Type) [CommRing R] (D d count : PTm k) (e : Fin k → ℕ)
    (A : Fin (termValue count e) → Filling D d e)
    (v : (j : Columns d e) → Rows D d e j → Height D d e j →
      Fin (termValue (diagramLabelCount D) e))
    (hv : ∀ j r c, originalLabel D d e j r c = (v j r c).val)
    (i : Fin (termValue count e)) :
    let P := fillingFamilyCode D d count e A
    markingOver R (entry (diagramPolynomials D P d count) (num i.val)) d e
      (diagram_labels_in D P d count e i) = fillingProduct R D d e v (A i) := by
  let P := fillingFamilyCode D d count e A
  let F := entry (diagramPolynomials D P d count) (num i.val)
  let h (j : Columns d e) := termValue (height (entry D (num j.val))) e
  let V (j : Columns d e) (r c : Fin (h j)) := v j (A i j r) c
  have hh (j : Columns d e) : termValue (sndT (entry F (num j.val))) e = h j :=
    read_marked_height D P d count e i j
  have hc (j : Columns d e) (r c : Fin (termValue (sndT (entry F (num j.val))) e)) :
      termValue (cell (fstT (entry F (num j.val))) (num r.val) (num c.val)) e =
        (V j (r.cast (hh j)) (c.cast (hh j))).val := by
    let S := fstT (entry F (num j.val))
    calc
      _ = termValue (cell S (num (r.cast (hh j)).val) (num (c.cast (hh j)).val)) e :=
        (termValue_cell_fin_cast S e (hh j) r c).symm
      _ = originalLabel D d e j (A i j (r.cast (hh j))) (c.cast (hh j)) :=
        read_original_label D d count e A i j (r.cast (hh j)) (c.cast (hh j))
      _ = _ := hv j (A i j (r.cast (hh j))) (c.cast (hh j))
  exact markingOver_eq_from_cells R F d e (diagram_labels_in D P d count e i) h V hh hc

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingMarkingReading
