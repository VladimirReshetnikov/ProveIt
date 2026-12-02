import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantExpansion
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarColumnSelection

/-!
# Ordered choices in the determinant of a rectangular product

The inner width `b` of the product is independent of the square output
size `m`. An ordered choice is a length-`m` base-`b` word. The determinant
is the sum over all such words of the determinant of the selected left
columns times the corresponding right column factors.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.GaussianScalarRectangularDeterminant

open_ipra
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianPolynomialDeterminantTerms (cell signPoint subst_signPoint)
open GaussianPolynomialDeterminant (wordCode subst_wordCode)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalMatrixFiniteSums
  (productBody productData product_body_at scalarData scalarFields scalar_fields_at subst_scalarData subst_scalarFields scalarDot)
open GaussianScalarDeterminant
  (scalarDet subst_scalarDet rawProduct subst_rawProduct factorBody factorData subst_factorData factor_body_at
    signedBody signedTerm signed_body_at scalar_leibniz)
open GaussianScalarDeterminantExpansion
  (leftEntry rightEntry dotEntry left_entry_at right_entry_at dot_entry_at choice_product_split)
open GaussianRationalTupleExpansion
  (tupleBody tupleData subst_tupleData tupleSum choiceBody choiceData subst_choiceData
    choiceProduct subst_choiceProduct choice_body_at tuple_body_at)
open GaussianRationalFiniteSum (termsEqual multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini
  (row rowFirst rowBody rowSumBody row_entry row_sum_at columnFirst column columnBody column_entry columnSumBody column_sum_at)
local notation "wordDigit" => Foundations.RuntimePermutationWords.digit
local notation "retainedCount" => Foundations.RuntimePermutationWords.count

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Multiply an `m × b` table by a `b × m` table using the actual dot sums. -/
def rectangularProduct (A B b m : PTm n) : PTm n := table productBody m m (productData A B b)
ipra_subst rectangularProduct

theorem rectangular_product_lookup (A B b m r j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx]
    cell (rectangularProduct A B b m) r j ≐ scalarDot A B b r j :=
  (table_lookup productBody m m (productData A B b) r j hr hj).eqTrans (product_body_at _ _ _ _ _)

/-- At column `j`, retain column `digit b u j` of the left table. -/
def selectedColumns (A b m u : PTm n) : PTm n :=
  table GaussianScalarColumnSelection.columnBody m m (GaussianScalarColumnSelection.data A b u)
ipra_subst selectedColumns

theorem selected_columns_lookup (A b m u r j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx]
    cell (selectedColumns A b m u) r j ≐ cell A r (wordDigit b u j) := by
  let x := GaussianScalarColumnSelection.data A b u
  have e : Γ ⊢[PRAAx] cell (selectedColumns A b m u) r j ≐
      cell (fstT x) r (wordDigit (fstT (sndT x)) (sndT (sndT x)) j) := by
    simpa [x,selectedColumns,GaussianScalarColumnSelection.columnBody] using
      table_lookup GaussianScalarColumnSelection.columnBody m m x r j hr hj
  exact e.eqTrans (GaussianScalarColumnSelection.cell_congr (fst_pair _ _) (.eqRefl _)
    (Foundations.RuntimeAdjacentPermutationSwap.digit_congr (snd_pair _ _).fstE
      (snd_pair _ _).sndE (.eqRefl _)))

/-- Product of the right entries at rows chosen independently for each column. -/
def rightProduct (B b m u : PTm n) : PTm n :=
  choiceProduct rightEntry b m u (scalarData zero B zero zero)
ipra_subst rightProduct

theorem right_product_factor_at (B b u j : PTm n) : Γ ⊢[PRAAx]
    inst2 (choiceBody rightEntry) j (choiceData b u (scalarData zero B zero zero)) ≐
      cell B (wordDigit b u j) j :=
  (choice_body_at _ _ _ _ _).eqTrans (right_entry_at _ _ _ _ _ _)

private theorem row_at (A B b m w j : PTm n) : Γ ⊢[PRAAx]
    GaussianRationalFubini.row dotEntry j b (GaussianRationalMatrixFiniteSums.scalarData A B m w) ≐ GaussianRationalMatrixFiniteSums.scalarDot A B b (wordDigit m w j) j := by
  apply GaussianRationalFiniteSum.sum_congr_bounded
  refine .allI (.impI ?_)
  simpa only [Syn.shift,GaussianRationalFubini.row,GaussianRationalMatrixFiniteSums.subst_scalarData,Foundations.RuntimePermutationWords.subst_digit,subst_pairT] using
    (GaussianRationalFubini.row_entry dotEntry (Syn.shift j) (var 0)
      (GaussianRationalMatrixFiniteSums.scalarData (Syn.shift A) (Syn.shift B) (Syn.shift m) (Syn.shift w))).eqTrans
      ((dot_entry_at (Syn.shift A) (Syn.shift B) (Syn.shift m) (Syn.shift w) (Syn.shift j) (var 0)).eqTrans
        (GaussianRationalMatrixFiniteSums.scalar_body_at (Syn.shift A) (Syn.shift B) (wordDigit (Syn.shift m) (Syn.shift w) (Syn.shift j))
          (Syn.shift j) (var 0)).eqSymm)

private theorem product_word_expansion (A B b m w : PTm n) : Γ ⊢[PRAAx]
    GaussianScalarDeterminant.rawProduct (rectangularProduct A B b m) m w ≐ GaussianRationalTupleExpansion.tupleSum dotEntry b m (GaussianRationalMatrixFiniteSums.scalarData A B m w) := by
  have h : Γ ⊢[PRAAx] termsEqual GaussianScalarDeterminant.factorBody (GaussianRationalFubini.rowSumBody dotEntry) m
      (GaussianScalarDeterminant.factorData (rectangularProduct A B b m) m w) (pairT b (GaussianRationalMatrixFiniteSums.scalarData A B m w)) := by
    refine .allI (.impI ?_)
    let A' := Syn.shift A
    let B' := Syn.shift B
    let b' := Syn.shift b
    let m' := Syn.shift m
    let w' := Syn.shift w
    have hj : lt (var 0) m' :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) m' := Prf.hyp0
    have hr := Foundations.RuntimePermutationWords.digit_bound m' w' (var 0) hj
    have e := (GaussianScalarDeterminant.factor_body_at (rectangularProduct A' B' b' m') m' w' (var 0)).eqTrans
      ((rectangular_product_lookup A' B' b' m' (wordDigit m' w' (var 0)) (var 0) hr hj).eqTrans
        ((row_at A' B' b' m' w' (var 0)).eqSymm.eqTrans
          (GaussianRationalFubini.row_sum_at dotEntry (var 0) b' (GaussianRationalMatrixFiniteSums.scalarData A' B' m' w')).eqSymm))
    simpa only [A',B',b',m',w',Syn.shift,GaussianScalarDeterminant.subst_factorData,subst_rectangularProduct,GaussianRationalMatrixFiniteSums.subst_scalarData,subst_pairT] using e
  exact (GaussianRationalFiniteProduct.product_congr_bounded _ _ _ _ _ h).eqTrans (GaussianRationalTupleExpansion.expansion_total dotEntry b m _)

/-- The retained-rank sign times the contribution of one arbitrary choice word. -/
private def signedChoiceEntry : PTm 3 :=
  let x := var 2
  let m := scalarFields x 2
  let b := scalarFields x 3
  let w := wordCode m (var 0)
  qmul (signPoint m w)
    (choiceProduct dotEntry b m (var 1)
      (scalarData (scalarFields x 0) (scalarFields x 1) m w))

private theorem signed_choice_at (A B b m t u : PTm n) : Γ ⊢[PRAAx]
    inst3 signedChoiceEntry t u (scalarData A B m b) ≐
      qmul (signPoint m (wordCode m t))
        (choiceProduct dotEntry b m u (scalarData A B m (wordCode m t))) := by
  let x := scalarData A B m b
  have hm : Γ ⊢[PRAAx] scalarFields x 2 ≐ m := scalar_fields_at A B m b 2
  have hb : Γ ⊢[PRAAx] scalarFields x 3 ≐ b := scalar_fields_at A B m b 3
  have hw : Γ ⊢[PRAAx] wordCode (scalarFields x 2) t ≐ wordCode m t := by
    simpa only [inst2,subst_wordCode,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      (congrInst2 (wordCode (var 0) (var 1)) hm (Prf.eqRefl (Γ := Γ) t))
  simp only [signedChoiceEntry,inst3,GaussianRationalHorner.subst_qmul,subst_signPoint,
    subst_choiceProduct,subst_scalarData,subst_wordCode,subst_scalarFields,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  refine qmul_congr ?_ (GaussianRationalTupleExpansion.choice_product_congr _ hb hm (.eqRefl _) ?_)
  · simpa only [x,inst2,subst_signPoint,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      (congrInst2 (signPoint (var 0) (var 1)) hm hw)
  · exact congrPairT (scalar_fields_at _ _ _ _ 0)
      (congrPairT (scalar_fields_at _ _ _ _ 1) (congrPairT hm hw))

private theorem signed_choice_row (A B b m t : PTm n) : Γ ⊢[PRAAx]
    row signedChoiceEntry t (pw b m) (scalarData A B m b) ≐ signedTerm (rectangularProduct A B b m) m t := by
  let w := wordCode m t
  let sign := signPoint m w
  let x := scalarData A B m w
  have h : Γ ⊢[PRAAx] termsEqual (rowBody signedChoiceEntry) (multiplyBody (tupleBody dotEntry))
      (pw b m) (pairT t (scalarData A B m b)) (pairT sign (tupleData b m x)) := by
    refine .allI (.impI ?_)
    let A' := Syn.shift A
    let B' := Syn.shift B
    let b' := Syn.shift b
    let m' := Syn.shift m
    let t' := Syn.shift t
    let w' := wordCode m' t'
    let x' := scalarData A' B' m' w'
    let sign' := signPoint m' w'
    let Δ := lt (var 0) (pw b' m') :: Γ.map Fm.shift
    have e : Δ ⊢[PRAAx] inst2 (rowBody signedChoiceEntry) (var 0) (pairT t' (scalarData A' B' m' b')) ≐
        inst2 (multiplyBody (tupleBody dotEntry)) (var 0) (pairT sign' (tupleData b' m' x')) :=
      (row_entry _ _ _ _).eqTrans ((signed_choice_at A' B' b' m' t' (var 0)).eqTrans
        ((multiply_body_at (tupleBody dotEntry) sign' (var 0) (tupleData b' m' x')).eqTrans
          (qmul_congr (.eqRefl _) (tuple_body_at dotEntry b' m' x' (var 0)))).eqSymm)
    simpa only [Δ,A',B',b',m',t',w',x',sign',w,sign,x,Syn.shift,subst_pairT,subst_scalarData,
      GaussianRationalTupleExpansion.subst_tupleData,subst_wordCode,subst_signPoint,subst_ap2] using e
  have first := GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ h
  have second := sum_multiply (Γ := Γ) (tupleBody dotEntry) sign (pw b m) (tupleData b m x)
  have third := qmul_congr (Prf.eqRefl (Γ := Γ) sign) (product_word_expansion (Γ := Γ) A B b m w).eqSymm
  exact first.eqTrans (second.eqTrans third)

/-- Move the arbitrary-choice sum outside the original retained-rank sum. -/
private theorem determinant_choice_sum (A B b m : PTm n) : Γ ⊢[PRAAx]
    scalarDet (rectangularProduct A B b m) m ≐ columnFirst signedChoiceEntry (retainedCount m) (pw b m) (scalarData A B m b) := by
  have h : Γ ⊢[PRAAx] termsEqual signedBody (rowSumBody signedChoiceEntry)
      (retainedCount m) (pairT (rectangularProduct A B b m) m) (pairT (pw b m) (scalarData A B m b)) := by
    refine .allI (.impI ?_)
    let A' := Syn.shift A
    let B' := Syn.shift B
    let b' := Syn.shift b
    let m' := Syn.shift m
    let Δ := lt (var 0) (retainedCount m') :: Γ.map Fm.shift
    have e : Δ ⊢[PRAAx] inst2 (rowSumBody signedChoiceEntry) (var 0)
        (pairT (pw b' m') (scalarData A' B' m' b')) ≐ inst2 signedBody (var 0) (pairT (rectangularProduct A' B' b' m') m') :=
      (row_sum_at _ _ _ _).eqTrans ((signed_choice_row A' B' b' m' (var 0)).eqTrans (signed_body_at _ _ _).eqSymm)
    simpa only [Δ,A',B',b',m',Syn.shift,subst_pairT,subst_rectangularProduct,subst_ap2,subst_scalarData,
      Foundations.RuntimePermutationWords.subst_count] using e.eqSymm
  have first := scalar_leibniz (Γ := Γ) (rectangularProduct A B b m) m
  have second := GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ h
  have third := GaussianRationalFubini.fubini (Γ := Γ) signedChoiceEntry
    (retainedCount m) (pw b m) (scalarData A B m b)
  exact first.eqTrans (second.eqTrans third)

/-- The left factors read the selected columns of the original left matrix. -/
private theorem left_choice (A B b m w u : PTm n) : Γ ⊢[PRAAx]
    choiceProduct leftEntry b m u (scalarData A B m w) ≐ rawProduct (selectedColumns A b m u) m w := by
  apply GaussianRationalFiniteProduct.product_congr_bounded
  refine .allI (.impI ?_)
  let A' := Syn.shift A
  let B' := Syn.shift B
  let b' := Syn.shift b
  let m' := Syn.shift m
  let w' := Syn.shift w
  let u' := Syn.shift u
  let j : PTm (n + 1) := var 0
  let Δ := lt j m' :: Γ.map Fm.shift
  have hj : Δ ⊢[PRAAx] lt j m' := Prf.hyp0
  have hr := Foundations.RuntimePermutationWords.digit_bound m' w' j hj
  have first := choice_body_at (Γ := Δ) leftEntry b' u' (scalarData A' B' m' w') j
  have second := left_entry_at (Γ := Δ) A' B' m' w' j (wordDigit b' u' j)
  have selectedFactor := factor_body_at (Γ := Δ) (selectedColumns A' b' m' u') m' w' j
  have originalCell := selected_columns_lookup (Γ := Δ) A' b' m' u' (Foundations.RuntimePermutationWords.digit m' w' j) j hr hj
  have e := first.eqTrans (second.eqTrans ((selectedFactor.eqTrans originalCell).eqSymm))
  simpa only [Δ,j,A',B',b',m',w',u',Syn.shift,subst_choiceData,subst_scalarData,subst_factorData,subst_selectedColumns] using e

private theorem right_choice (A B b m w u : PTm n) : Γ ⊢[PRAAx]
    choiceProduct rightEntry b m u (scalarData A B m w) ≐ rightProduct B b m u := by
  apply GaussianRationalFiniteProduct.product_congr_bounded
  refine .allI (.impI ?_)
  let A' := Syn.shift A
  let B' := Syn.shift B
  let b' := Syn.shift b
  let m' := Syn.shift m
  let w' := Syn.shift w
  let u' := Syn.shift u
  let j : PTm (n + 1) := var 0
  let Δ := lt j m' :: Γ.map Fm.shift
  have first := choice_body_at (Γ := Δ) rightEntry b' u' (scalarData A' B' m' w') j
  have second := right_entry_at (Γ := Δ) A' B' m' w' j (wordDigit b' u' j)
  have third := right_product_factor_at (Γ := Δ) B' b' u' j
  simpa only [rightProduct,Δ,j,A',B',b',m',w',u',Syn.shift,subst_choiceData,subst_scalarData,
    ConciseIPRA.PTm.subst_zero] using first.eqTrans (second.eqTrans third.eqSymm)

private theorem signed_choice_factor (A B b m t u : PTm n) : Γ ⊢[PRAAx]
    inst3 signedChoiceEntry t u (scalarData A B m b) ≐
      qmul (rightProduct B b m u) (signedTerm (selectedColumns A b m u) m t) := by
  let w := wordCode m t
  have split := choice_product_split (Γ := Γ) b m u (scalarData A B m w)
  have factors := split.eqTrans (qmul_congr (left_choice A B b m w u) (right_choice A B b m w u))
  have first := (signed_choice_at (Γ := Γ) A B b m t u).eqTrans (qmul_congr (.eqRefl (signPoint m w)) factors)
  have assoc := qmul_associative (Γ := Γ) (signPoint m w) (rawProduct (selectedColumns A b m u) m w) (rightProduct B b m u)
  exact first.eqTrans (assoc.eqSymm.eqTrans (qmul_commutative _ _))

private theorem choice_column (A B b m u : PTm n) : Γ ⊢[PRAAx]
    column signedChoiceEntry u (retainedCount m) (scalarData A B m b) ≐
      qmul (rightProduct B b m u) (scalarDet (selectedColumns A b m u) m) := by
  let N := retainedCount m
  let p := pairT (selectedColumns A b m u) m
  have terms : Γ ⊢[PRAAx] termsEqual (columnBody signedChoiceEntry) (multiplyBody signedBody)
      N (pairT u (scalarData A B m b)) (pairT (rightProduct B b m u) p) := by
    refine .allI (.impI ?_)
    let A' := Syn.shift A
    let B' := Syn.shift B
    let b' := Syn.shift b
    let m' := Syn.shift m
    let u' := Syn.shift u
    let N' := retainedCount m'
    let t : PTm (n + 1) := var 0
    let p' := pairT (selectedColumns A' b' m' u') m'
    let Δ := lt t N' :: Γ.map Fm.shift
    have first := column_entry (Γ := Δ) signedChoiceEntry t u' (scalarData A' B' m' b')
    have second := signed_choice_factor (Γ := Δ) A' B' b' m' t u'
    have third := (multiply_body_at (Γ := Δ) signedBody (rightProduct B' b' m' u') t p').eqTrans
      (qmul_congr (.eqRefl _) (signed_body_at (selectedColumns A' b' m' u') m' t))
    have e := first.eqTrans (second.eqTrans third.eqSymm)
    simpa only [Δ,N',p',t,A',B',b',m',u',N,p,Syn.shift,subst_pairT,subst_selectedColumns,subst_rightProduct,
      subst_scalarData,Foundations.RuntimePermutationWords.subst_count] using e
  have first := GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms
  have second := sum_multiply (Γ := Γ) signedBody (rightProduct B b m u) N p
  have third := qmul_congr (Prf.eqRefl (Γ := Γ) (rightProduct B b m u)) (scalar_leibniz (selectedColumns A b m u) m).eqSymm
  exact first.eqTrans (second.eqTrans third)

/-- Pack the common tables, square output size, and inner width. -/
def orderedData (A B b m : PTm n) : PTm n := scalarData A B m b
ipra_subst orderedData

/-- Contribution of a single ordered choice word before sorting. -/
def orderedBody : PTm 2 :=
  let x := var 1
  let m := scalarFields x 2
  let b := scalarFields x 3
  let u := var 0
  qmul (scalarDet (selectedColumns (scalarFields x 0) b m u) m)
    (rightProduct (scalarFields x 1) b m u)

def orderedSum (A B b m : PTm n) : PTm n :=
  GaussianRationalFiniteSum.sum orderedBody (pw b m) (orderedData A B b m)
ipra_subst orderedSum

theorem ordered_body_at (A B b m u : PTm n) : Γ ⊢[PRAAx]
    inst2 orderedBody u (orderedData A B b m) ≐
      qmul (scalarDet (selectedColumns A b m u) m) (rightProduct B b m u) := by
  let body : PTm 5 := qmul (scalarDet (selectedColumns (var 0) (var 3) (var 2) (var 4)) (var 2))
    (rightProduct (var 1) (var 3) (var 2) (var 4))
  ipra_congr body with [scalar_fields_at (Γ := Γ) A B m b 0, scalar_fields_at A B m b 1,
    scalar_fields_at A B m b 2, scalar_fields_at A B m b 3, Prf.eqRefl u]
    using [orderedBody,orderedData,body,inst2]

/-- The actual determinant of the product equals the sum over all ordered choices. -/
theorem determinant_ordered_sum (A B b m : PTm n) : Γ ⊢[PRAAx]
    scalarDet (rectangularProduct A B b m) m ≐ orderedSum A B b m := by
  have h : Γ ⊢[PRAAx] termsEqual (columnSumBody signedChoiceEntry) orderedBody (pw b m)
      (pairT (retainedCount m) (scalarData A B m b)) (orderedData A B b m) := by
    refine .allI (.impI ?_)
    let A' := Syn.shift A
    let B' := Syn.shift B
    let b' := Syn.shift b
    let m' := Syn.shift m
    let Δ := lt (var 0) (pw b' m') :: Γ.map Fm.shift
    have e := (column_sum_at (Γ := Δ) signedChoiceEntry (var 0) (retainedCount m') (scalarData A' B' m' b')).eqTrans
      ((choice_column A' B' b' m' (var 0)).eqTrans
        ((qmul_commutative _ _).eqTrans (ordered_body_at A' B' b' m' (var 0)).eqSymm))
    simpa only [Δ,A',B',b',m',Syn.shift,subst_pairT,subst_ap2,Foundations.RuntimePermutationWords.subst_count,subst_scalarData,subst_orderedData] using e
  exact (determinant_choice_sum A B b m).eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ h)

/-- The generic numerical producer for the full ordered sum. -/
def orderedSumF : PR 4 := PTm.toPR (orderedSum (var 0) (var 1) (var 2) (var 3))
def run (A B b m : PTm n) : PTm n := app orderedSumF ![A,B,b,m]
ipra_subst run

theorem program_at (A B b m : PTm n) : Γ ⊢[PRAAx] run A B b m ≐ orderedSum A B b m := by
  simpa [run,orderedSumF] using toPR_eq (Γ := Γ) (orderedSum (var 0) (var 1) (var 2) (var 3)) ![A,B,b,m]

theorem determinant_ordered_sum_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (scalarDet (rectangularProduct (var 0) (var 1) (var 2) (var 3)) (var 3) ≐
      run (var 0) (var 1) (var 2) (var 3)) :=
  closeUniv 4 ((determinant_ordered_sum _ _ _ _).eqTrans (program_at _ _ _ _).eqSymm)

end LeanProofs.IPRA.Analysis.GaussianScalarRectangularDeterminant
