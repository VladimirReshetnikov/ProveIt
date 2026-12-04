import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingDiagramGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingRankReading
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardBoundedNumerals

/-!
# A shared Kronecker radix computed from the diagram

The selected entries of a marking can vary, but its column heights
are the original diagram heights. Sum those heights before reading
any marking, then add two. This radix covers all the original marked
polynomials and works for an empty diagram.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDiagramRadix

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.ConciseIPRA (TermModel)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry drop subst_drop drop_zero drop_succ)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalarFields)
open TerminalFillingSelectedSpecialization (selectLabels subst_selectLabels selected_label_at)
open TerminalFillingDiagramRows (rowLabels label_height_at label_matrix_at label_rows_at label_columns_at diagramPolynomials subst_diagramPolynomials diagram_polynomial_at)
open TerminalFillingDiagramGrid (markedRowsValid markedFullRank valueRankIdentity diagram_value_rows_rank)
open TerminalFillingProductAction (height subst_height dimension selectedLabelColumn selected_label_column_at fillingValid)
open TerminalFillingPolynomialProduct (column)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape)
open TerminalFillingRankReading (marked_full_rank_holds)
open TerminalMarkedRankNumerals (prove_marked_full_rank_at_numerals)
open TerminalMarkedCoefficientBudget (markingDegreeBound)
open TerminalFillingDeterminantReading (fillingLabelsIn markingPolynomial)
open StandardArithmetic (holds_lt eval_sumF eval_inst2)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardBoundedNumerals (prove_bounded_at_numerals)

open scoped Fm BigOperators

set_option autoImplicit false

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def originalHeightBody : PTm 2 := height (entry (var 1) (var 0))
private def markingHeightBody : PTm 2 := sndT (entry (var 1) (var 0))

/-- The degree budget from the actual original column heights. -/
def diagramDegree (D d : PTm k) : PTm k := ap2 (sumF originalHeightBody) d D

/-- Sum the heights read by the existing selected polynomial compiler. -/
def markingDegree (F d : PTm k) : PTm k := ap2 (sumF markingHeightBody) d F

/-- Use the same original diagram radix for all its fillings. -/
def diagramRadix (D d : PTm k) : PTm k := succ (succ (diagramDegree D d))

ipra_subst diagramDegree [subst_ap2]
ipra_subst markingDegree [subst_ap2]
ipra_subst diagramRadix [subst_diagramDegree,ConciseIPRA.PTm.subst_succ]

theorem marked_column_height (D P d count i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i count) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] sndT (entry (entry (diagramPolynomials D P d count) i) j) ≐ height (entry D j) := by
  let A := rowLabels D (entry P i) d
  let c := entry A j
  have rows := diagram_polynomial_at D P d count i hi
  have read := (LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr rows (.eqRefl j)).eqTrans
    (selected_label_column_at A d j hj)
  have sh : Γ ⊢[PRAAx] sndT (selectedLabelColumn c) ≐ height c := by
    unfold selectedLabelColumn column
    exact snd_pair _ _
  exact (congrSnd read).eqTrans (sh.eqTrans (label_height_at D (entry P i) d j hj))

theorem marked_degree_eq (D P d count i : PTm k) (hi : Γ ⊢[PRAAx] lt i count) :
    Γ ⊢[PRAAx] markingDegree (entry (diagramPolynomials D P d count) i) d ≐ diagramDegree D d := by
  unfold markingDegree diagramDegree
  refine sum_congr_bounded markingHeightBody originalHeightBody _ _ _ (.allI (.impI ?_))
  let j : PTm (k+1) := var 0
  let Δ := lt j (Syn.shift d) :: Γ.map Fm.shift
  have eq := marked_column_height (Γ := Δ) (Syn.shift D) (Syn.shift P) (Syn.shift d)
    (Syn.shift count) (Syn.shift i) j (Order.shift_lt hi).wk Prf.hyp0
  simpa only [Δ,j,markingHeightBody,originalHeightBody,inst2,subst_height,subst_entry,subst_sndT,
    subst_diagramPolynomials,Syn.shift,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using eq

theorem diagram_radix_positive (D d : PTm k) : Γ ⊢[PRAAx] lt one (diagramRadix D d) :=
  Order.lt_succ_of_le (Order.succ_le_succ (zero_le (diagramDegree D d)))

theorem marked_degree_lt_radix (D P d count i : PTm k) (hi : Γ ⊢[PRAAx] lt i count) :
    Γ ⊢[PRAAx] lt (markingDegree (entry (diagramPolynomials D P d count) i) d) (diagramRadix D d) :=
  lt_congr (marked_degree_eq D P d count i hi).eqSymm (.eqRefl _)
    (Order.lt_succ_of_le (le_succ_self (diagramDegree D d)))

theorem marking_degree_read (F d : PTm k) (e : Fin k → ℕ) :
    termValue (markingDegree F d) e = markingDegreeBound F d e := by
  unfold markingDegree markingDegreeBound
  rw [eval_sumF, Fin.sum_univ_eq_sum_range
    (fun j : ℕ => termValue (sndT (entry F (num j))) e) (termValue d e)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have eq : inst2 markingHeightBody (num j : PTm k) F = sndT (entry F (num j)) := by
    simp only [inst2,markingHeightBody,subst_sndT,subst_entry,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [← eq, eval_inst2, eval_numeral]

/-- The first component of a pair code is at most the code. -/
theorem first_projection_le (x : PTm k) : Γ ⊢[PRAAx] le (fstT x) x :=
  Common.monus_le_self _ _

private theorem self_le_square (x : PTm k) : Γ ⊢[PRAAx] le x (x*x) := by
  refine .orE (zero_or_succ x) ?_ ?_
  · exact le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _)
  · have ge : ((x ≐ succ (pred x)) :: Γ) ⊢[PRAAx] le one x :=
      le_congr (.eqRefl _) Prf.hyp0.eqSymm (Order.succ_le_succ (zero_le (pred x)))
    exact le_congr (Common.mul_one_right x) (.eqRefl _) (mul_le_mul_left x ge)

/-- The second component of a pair code is at most the code. -/
theorem second_projection_le (x : PTm k) : Γ ⊢[PRAAx] le (sndT x) x :=
  le_trans (Common.monus_le_self _ _) (le_trans (self_le_square _) (isqrt_le x))

private theorem drop_le_code (i x : PTm k) : Γ ⊢[PRAAx] le (drop i x) x := by
  let P : Fm PTm (k+1) := le (drop (var 0) (Syn.shift x)) (Syn.shift x)
  suffices e : Γ ⊢[PRAAx] P.subst (Syn.inst i) by
    simpa only [P,subst_le,subst_drop,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using e
  refine qfIndUpTo i trivial ?_ ?_
  · simpa only [P,subst_le,subst_drop,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using
      (le_congr (drop_zero (Γ := Γ) x).eqSymm (.eqRefl x) (le_refl x))
  · simp only [P,subst_le,subst_drop,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
    refine .impI (le_congr (drop_succ _ _).eqSymm (.eqRefl _) ?_)
    exact le_trans (second_projection_le _) Prf.hyp1

/-- A numerical sequence entry is at most the sequence code. -/
theorem entry_le_code (A i : PTm k) : Γ ⊢[PRAAx] le (entry A i) A :=
  le_trans (first_projection_le _) (le_trans (drop_le_code _ _) (second_projection_le A))

/-- A bound on all variable labels decoded from the original diagram code. -/
def diagramLabelCount (D : PTm k) : PTm k := succ D

ipra_subst diagramLabelCount [ConciseIPRA.PTm.subst_succ]

/-- A compiled label reads the original matrix at the marked local
row selector and the original column selector. -/
theorem marked_label_at (D P d count i j r c : PTm k)
    (hi : Γ ⊢[PRAAx] lt i count) (hj : Γ ⊢[PRAAx] lt j d)
    (hr : Γ ⊢[PRAAx] lt r (height (entry D j))) (hc : Γ ⊢[PRAAx] lt c (height (entry D j))) :
    Γ ⊢[PRAAx] cell (fstT (entry (entry (diagramPolynomials D P d count) i) j)) r c ≐
      cell (scalarFields (fstT (entry D j)) 0) (entry (entry (entry P i) j) r)
        (entry (scalarFields (fstT (entry D j)) 3) c) := by
  let A := rowLabels D (entry P i) d
  let a := entry A j
  let E := scalarFields (fstT a) 0
  let R := scalarFields (fstT a) 2
  let C := scalarFields (fstT a) 3
  have rows := diagram_polynomial_at D P d count i hi
  have read := (LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr rows (.eqRefl j)).eqTrans
    (selected_label_column_at A d j hj)
  have head := (congrFst read).eqTrans (fst_pair (selectLabels E R C (height a)) (height a))
  have hs := (label_height_at D (entry P i) d j hj).eqSymm
  have selected := selected_label_at E R C (height a) r c (lt_congr (.eqRefl r) hs hr)
    (lt_congr (.eqRefl c) hs hc)
  have eq : Γ ⊢[PRAAx] cell (fstT (entry (entry (diagramPolynomials D P d count) i) j)) r c ≐
      cell E (entry R r) (entry C c) := by
    refine Prf.eqTrans ?_ selected
    ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [head,.eqRefl r,.eqRefl c]
  refine eq.eqTrans ?_
  ipra_congr (cell (var 0) (entry (var 1) (var 3)) (entry (var 2) (var 4)) : PTm 5)
    with [label_matrix_at D (entry P i) d j hj, label_rows_at D (entry P i) d j hj,
      label_columns_at D (entry P i) d j hj, .eqRefl r, .eqRefl c]

theorem marked_label_lt_count (D P d count i j r c : PTm k)
    (hi : Γ ⊢[PRAAx] lt i count) (hj : Γ ⊢[PRAAx] lt j d)
    (hr : Γ ⊢[PRAAx] lt r (height (entry D j))) (hc : Γ ⊢[PRAAx] lt c (height (entry D j))) :
    Γ ⊢[PRAAx] lt (cell (fstT (entry (entry (diagramPolynomials D P d count) i) j)) r c)
      (diagramLabelCount D) := by
  let x := entry D j
  let E := scalarFields (fstT x) 0
  let R := entry (entry P i) j
  let C := scalarFields (fstT x) 3
  have cap : Γ ⊢[PRAAx] le E D := by
    change Γ ⊢[PRAAx] le (fstT (fstT x)) D
    exact le_trans (first_projection_le _) (le_trans (first_projection_le _) (entry_le_code D j))
  exact lt_congr (marked_label_at D P d count i j r c hi hj hr hc).eqSymm (.eqRefl _) (Order.lt_succ_of_le
    (le_trans (entry_le_code (entry E (entry R r)) (entry C c))
      (le_trans (entry_le_code E (entry R r)) cap)))

theorem diagram_labels_in (D P d count : PTm k) (e : Fin k → ℕ)
    (i : Fin (termValue count e)) :
    fillingLabelsIn (entry (diagramPolynomials D P d count) (num i.val)) d e (termValue (diagramLabelCount D) e) := by
  intro j
  let A := entry (entry (diagramPolynomials D P d count) (num i.val)) (num j.val)
  intro r c
  have hr : r.val < termValue (sndT A) e := r.isLt
  have hc : c.val < termValue (sndT A) e := c.isLt
  have dim : termValue (sndT A) e = termValue (height (entry D (num j.val))) e := by
    have q : ([] : List (Fm PTm k)) ⊢[PRAAx] lt (num i.val) count ⟶ lt (num j.val) d ⟶
        sndT A ≐ height (entry D (num j.val)) :=
      .impI (.impI (marked_column_height D P d count (num i.val) (num j.val) Prf.hyp1 Prf.hyp0))
    exact naturalTerms_sound q e (by simp)
      ((holds_lt _ _ e).2 (by simpa only [eval_numeral] using i.isLt))
      ((holds_lt _ _ e).2 (by simpa only [eval_numeral] using j.isLt))
  have q : ([] : List (Fm PTm k)) ⊢[PRAAx] lt (num i.val) count ⟶ lt (num j.val) d ⟶
      lt (num r.val) (height (entry D (num j.val))) ⟶ lt (num c.val) (height (entry D (num j.val))) ⟶
      lt (cell (fstT A) (num r.val) (num c.val)) (diagramLabelCount D) :=
    .impI (.impI (.impI (.impI (marked_label_lt_count D P d count (num i.val) (num j.val) (num r.val) (num c.val)
      Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))
  exact (holds_lt _ _ e).1 (naturalTerms_sound q e (by simp)
    ((holds_lt _ _ e).2 (by simpa only [eval_numeral] using i.isLt))
    ((holds_lt _ _ e).2 (by simpa only [eval_numeral] using j.isLt))
    ((holds_lt _ _ e).2 (by simpa only [eval_numeral,dim] using hr))
    ((holds_lt _ _ e).2 (by simpa only [eval_numeral,dim] using hc)))

/-- The only independence input concerns the actual original multivariate markings. -/
def originalMarkingIndependent (D P d count : PTm k) (e : Fin k → ℕ) : Prop :=
  LinearIndependent ℂ (fun (i : Fin (termValue count e)) =>
    markingPolynomial (entry (diagramPolynomials D P d count) (num i.val)) d e
      (diagram_labels_in D P d count e i))

theorem diagram_radix_gt_one (D d : PTm k) (e : Fin k → ℕ) : 1 < termValue (diagramRadix D d) e :=
  (holds_lt _ _ e).1 (naturalTerms_sound (diagram_radix_positive (Γ := []) D d) e (by simp))

theorem marked_degree_budget (D P d count : PTm k) (e : Fin k → ℕ) (i : Fin (termValue count e)) :
    markingDegreeBound (entry (diagramPolynomials D P d count) (num i.val)) d e <
      termValue (diagramRadix D d) e := by
  rw [← marking_degree_read _ d e]
  have h : ([] : List (Fm PTm k)) ⊢[PRAAx] lt (num i.val) count ⟶
      lt (markingDegree (entry (diagramPolynomials D P d count) (num i.val)) d) (diagramRadix D d) :=
    .impI (marked_degree_lt_radix D P d count (num i.val) Prf.hyp0)
  exact (holds_lt _ _ e).1 (naturalTerms_sound h e (by simp)
    ((holds_lt _ _ e).2 (by simpa only [eval_numeral] using i.isLt)))

/-- The marked rank holds at the computed radix in the standard natural-number model. -/
theorem diagram_rank_holds (D P d count : PTm k) (e : Fin k → ℕ)
    (hi : originalMarkingIndependent D P d count e) :
    naturalTerms.Holds (markedFullRank D P (diagramRadix D d) d count) e :=
  marked_full_rank_holds D P (diagramRadix D d) d count e (diagram_labels_in D P d count e)
    (diagram_radix_gt_one D d e) (marked_degree_budget D P d count e) hi

/-- At a fixed valuation, construct the object proof of this marked rank at the substituted numerals. -/
theorem prove_diagram_rank_at_numerals (D P d count : PTm k) (e : Fin k → ℕ)
    (hi : originalMarkingIndependent D P d count e) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      (markedFullRank D P (diagramRadix D d) d count).subst (fun i => num (e i)) :=
  prove_marked_full_rank_at_numerals D P (diagramRadix D d) d count e (diagram_rank_holds D P d count e hi)

/-- Use the computed marked rank proof in the original value-row theorem at these numerals. -/
theorem prove_diagram_value_rank_at_numerals (D P d count X columns : PTm k) (e : Fin k → ℕ)
    (hi : originalMarkingIndependent D P d count e)
    (hD : ([] : List (Fm PTm 0)) ⊢[PRAAx] (fillingValid D d).subst (fun i => num (e i)))
    (hP : ([] : List (Fm PTm 0)) ⊢[PRAAx] (markedRowsValid D P d count).subst (fun i => num (e i)))
    (hX : ([] : List (Fm PTm 0)) ⊢[PRAAx] (shape X count columns).subst (fun i => num (e i))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      (valueRankIdentity D P (diagramRadix D d) d count X columns).subst (fun i => num (e i)) := by
  let b := diagramRadix D d
  have rule : ([] : List (Fm PTm k)) ⊢[PRAAx] fillingValid D d ⟶ markedRowsValid D P d count ⟶
      shape X count columns ⟶ markedFullRank D P b d count ⟶ valueRankIdentity D P b d count X columns :=
    .impI (.impI (.impI (.impI (diagram_value_rows_rank D P b d count X columns
      Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp0 Prf.hyp1))))
  have hR := prove_diagram_rank_at_numerals D P d count e hi
  have closed := inst (Γ := ([] : List (Fm PTm 0))) rule (fun i => num (e i) : Fin k → PTm 0)
  simp only [Fm.subst_imp] at closed
  exact .impE (.impE (.impE (.impE closed hD) hP) hX) hR

private def selectionSyntax {n : ℕ} (P h b : PTm n) : BFm n :=
  .all h (.lt (entry (Syn.shift P) (var 0)) (Syn.shift b))

private def fillingValidSyntax (D d : PTm k) : BFm k :=
  .all d (
    let c := entry (Syn.shift D) (var 0)
    .and (selectionSyntax (scalarFields (fstT c) 2) (height c) (dimension c))
      (selectionSyntax (scalarFields (fstT c) 3) (height c) (dimension c)))

/-- Construct the object proof of a valid filling at the evaluated closed numerals. -/
theorem prove_filling_valid_at_numerals (D d : PTm k) (e : Fin k → ℕ)
    (valid : naturalTerms.Holds (fillingValid D d) e) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      (fillingValid D d).subst (fun i => num (e i)) :=
  prove_bounded_at_numerals (fillingValidSyntax D d) e valid

def markedRowsValidSyntax (D P d count : PTm k) : BFm k :=
  .all count (
    let D' := Syn.shift D
    let P' := entry (Syn.shift P) (var 0)
    .all (Syn.shift d) (
      let c := entry (Syn.shift D') (var 0)
      selectionSyntax (entry (Syn.shift P') (var 0)) (height c) (dimension c)))

theorem formula_markedRowsValid (D P d count : PTm k) :
    formula (markedRowsValidSyntax D P d count) = markedRowsValid D P d count := rfl

private def shapeSyntax (X count columns : PTm k) : BFm k :=
  .and (.eq (length X) count) (.all count
    (.eq (length (entry (Syn.shift X) (var 0))) (Syn.shift columns)))

/-- Construct the closed original value-row rank certificate from the standard-model
readings of the marking and input matrix, and independence of the marked polynomials. -/
theorem prove_diagram_value_rank_of_readings (D P d count X columns : PTm k) (e : Fin k → ℕ)
    (hi : originalMarkingIndependent D P d count e)
    (hD : naturalTerms.Holds (fillingValid D d) e)
    (hP : naturalTerms.Holds (markedRowsValid D P d count) e)
    (hX : naturalTerms.Holds (shape X count columns) e) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      (valueRankIdentity D P (diagramRadix D d) d count X columns).subst (fun i => num (e i)) :=
  prove_diagram_value_rank_at_numerals D P d count X columns e hi
    (prove_bounded_at_numerals (fillingValidSyntax D d) e hD)
    (prove_bounded_at_numerals (markedRowsValidSyntax D P d count) e hP)
    (prove_bounded_at_numerals (shapeSyntax X count columns) e hX)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDiagramRadix
