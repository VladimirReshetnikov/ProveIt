import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowFiberWords
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowMinor
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarRectangularDeterminant

/-!
# The signed contribution of one row-subset fiber

Fix the chosen rows in their subset order and run the actual retained
permutation program. The right factors, with the permutation sign, sum
to the determinant of the selected row minor. Moving the same
permutation through the selected columns of the left matrix supplies
precisely that sign.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSignedFiber

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qmul subst_qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteProduct (recodeBody product_congr_bounded product_recode recode_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (multiplyBody multiply_body_at sum_multiply)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianReciprocalHorner (qmul_associative)
open LeanProofs.IPRA.Analysis.GaussianRationalPowerAlgebra (qmul_commutative)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalValueEquality (equal_values_of_recode_equal)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode retained_word)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell signPoint subst_signPoint)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant
  (scalarDet scalarCellsEqual scalar_det_congr scalar_leibniz signed_body_at subst_scalarDet
    rawProduct subst_factorData factor_body_at)
open LeanProofs.IPRA.Analysis.GaussianScalarColumnSelection
  (columns subst_columns columns_lookup cell_congr selection_permutation)
open LeanProofs.IPRA.Analysis.GaussianScalarRectangularDeterminant
  (selectedColumns subst_selectedColumns selected_columns_lookup rightProduct subst_rightProduct
    right_product_factor_at orderedBody orderedData subst_orderedData ordered_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalTupleExpansion (choiceProduct choiceBody subst_choiceData)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalarData subst_scalarData)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantExpansion (rightEntry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (digit count subst_count digit_bound retained_bound checker_reflection)
open TerminalRowMultiplicity (digitRows subst_digitRows digit_rows_at)
open TerminalRowMinor (rowMinor subst_rowMinor row_minor_at)
open TerminalRowFiberWords (permutedWord subst_permutedWord permuted_word_at)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem raw_product_of_permuted_word (B b N s w : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] rawProduct (rowMinor B (digitRows b N s) N) N w ≐
      rightProduct B b N (permutedWord b N s w) := by
  unfold rawProduct rightProduct choiceProduct
  let f := choiceBody rightEntry
  let data := LeanProofs.IPRA.Analysis.GaussianRationalTupleExpansion.choiceData b (permutedWord b N s w) (scalarData zero B zero zero)
  refine (product_congr_bounded _ (recodeBody f) N _ data (.allI (.impI ?_))).eqTrans
    (product_recode f N data)
  let B' := Syn.shift B
  let b' := Syn.shift b
  let N' := Syn.shift N
  let s' := Syn.shift s
  let w' := Syn.shift w
  let j : PTm (n + 1) := var 0
  let Δ := lt j N' :: Γ.map Fm.shift
  let k := digit N' w' j
  let P := digitRows b' N' s'
  let u := permutedWord b' N' s' w'
  have hj : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
  have hk := digit_bound N' w' j hj
  have decoded := (digit_rows_at b' s' hk).eqTrans
    (permuted_word_at b' N' s' w' j (Order.shift_one_le hb).wk hj).eqSymm
  have old := (factor_body_at (Γ := Δ) (rowMinor B' P N') N' w' j).eqTrans
    (row_minor_at B' P hk hj)
  have term := (cell_congr (.eqRefl B') decoded (.eqRefl j)).eqTrans
    (right_product_factor_at B' b' u j).eqSymm
  simpa only [f, data, Δ, B', b', N', s', w', j, P, u, Syn.shift, subst_factorData, subst_rowMinor,
    subst_digitRows, subst_choiceData, subst_scalarData, subst_permutedWord, recode_body_at,
    ConciseIPRA.PTm.subst_zero] using old.eqTrans (recode_congr term)

private def rightFiberData (B b N s : PTm n) : PTm n := pairT B (pairT b (pairT N s))

ipra_subst rightFiberData [subst_pairT]

private def rightFiberTerm (B b N s t : PTm n) : PTm n :=
  qmul (signPoint N (wordCode N t)) (rightProduct B b N (permutedWord b N s (wordCode N t)))

ipra_subst rightFiberTerm [subst_qmul, subst_signPoint, subst_wordCode, subst_rightProduct, subst_permutedWord]

private def rightFiberBody : PTm 2 :=
  rightFiberTerm (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (sndT (sndT (sndT (var 1)))) (var 0)

private theorem right_fiber_at (B b N s t : PTm n) :
    Γ ⊢[PRAAx] inst2 rightFiberBody t (rightFiberData B b N s) ≐ rightFiberTerm B b N s t := by
  simp only [rightFiberBody, inst2, subst_rightFiberTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let d := rightFiberData B b N s
  have first : Γ ⊢[PRAAx] fstT d ≐ B := fst_pair _ _
  have rest : Γ ⊢[PRAAx] sndT d ≐ pairT b (pairT N s) := snd_pair _ _
  have tail := rest.sndE
  ipra_congr (rightFiberTerm (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [first, rest.fstE, tail.fstE, tail.sndE, .eqRefl t] using [subst_rightFiberTerm]

/-- The signed sum of the right factors for this fixed subset word. -/
def rightFiberSum (B b N s : PTm n) : PTm n :=
  LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum rightFiberBody (count N) (rightFiberData B b N s)

/-- The actual signed permutation fiber recovers the right row-minor determinant. -/
theorem right_fiber_sum_eq (B b N s : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] rightFiberSum B b N s ≐ scalarDet (rowMinor B (digitRows b N s) N) N := by
  refine (LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))).eqTrans
    (scalar_leibniz _ _).eqSymm
  let B' := Syn.shift B
  let b' := Syn.shift b
  let N' := Syn.shift N
  let s' := Syn.shift s
  let t : PTm (n + 1) := var 0
  let Δ := lt t (count N') :: Γ.map Fm.shift
  let M := rowMinor B' (digitRows b' N' s') N'
  have read := right_fiber_at (Γ := Δ) B' b' N' s' t
  have factors := raw_product_of_permuted_word (Γ := Δ) B' b' N' s' (wordCode N' t) (Order.shift_one_le hb).wk
  have e := read.eqTrans ((qmul_congr (.eqRefl _) factors.eqSymm).eqTrans (signed_body_at M N' t).eqSymm)
  simpa only [Δ, B', b', N', s', t, M, Syn.shift, subst_rightFiberData, subst_rowMinor, subst_digitRows,
    subst_count, subst_pairT] using e

private theorem left_columns_readback (A b N s w : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] scalarCellsEqual (selectedColumns A b N (permutedWord b N s w))
      (columns (selectedColumns A b N s) N w) N := by
  refine .allI (.impI (.allI (.impI ?_)))
  let A' := Syn.shift (Syn.shift A)
  let b' := Syn.shift (Syn.shift b)
  let N' := Syn.shift (Syn.shift N)
  let s' := Syn.shift (Syn.shift s)
  let w' := Syn.shift (Syn.shift w)
  let i : PTm (n + 1 + 1) := var 1
  let j : PTm (n + 1 + 1) := var 0
  let Δ := lt j N' :: (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i N' :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift N) Prf.hyp0).wk
  have hj : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
  have hk := digit_bound N' w' j hj
  have positive : Δ ⊢[PRAAx] le one b' := (Order.shift_one_le (Order.shift_one_le hb).wk).wk
  have left := (selected_columns_lookup A' b' N' (permutedWord b' N' s' w') i j hi hj).eqTrans
    (cell_congr (.eqRefl _) (.eqRefl _) (permuted_word_at b' N' s' w' j positive hj))
  have right := (columns_lookup (selectedColumns A' b' N' s') N' w' i j hi hj).eqTrans
    (selected_columns_lookup A' b' N' s' i (digit N' w' j) hi hk)
  have e := equal_values_of_recode_equal _ _ (recode_congr (left.eqTrans right.eqSymm))
  simpa only [Δ, A', b', N', s', w', i, j, Syn.shift, Syn.subst_subst, Syn.subst_var, Fin.succ_zero_eq_one,
    subst_selectedColumns, subst_permutedWord, subst_columns] using e

/-- Reordering a chosen subset of left columns contributes the determinant's actual permutation sign. -/
theorem left_columns_of_permuted_word (A b N s t : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (ht : Γ ⊢[PRAAx] lt t (count N)) :
    Γ ⊢[PRAAx] scalarDet (selectedColumns A b N (permutedWord b N s (wordCode N t))) N ≐
      qmul (signPoint N (wordCode N t)) (scalarDet (selectedColumns A b N s) N) := by
  let w := wordCode N t
  let L := selectedColumns A b N s
  have valid := (checker_reflection N w).iffMpr (retained_word N t ht)
  exact (scalar_det_congr _ _ _ (left_columns_readback A b N s w hb)).eqTrans
    (selection_permutation L N w (retained_bound N t ht) valid)

/-- Data for a fixed subset word and its two input tables. -/
def orderedFiberData (A B b N s : PTm n) : PTm n := pairT A (rightFiberData B b N s)

ipra_subst orderedFiberData [subst_pairT, subst_rightFiberData]

private def orderedFiberTerm (A B b N s t : PTm n) : PTm n :=
  inst2 orderedBody (permutedWord b N s (wordCode N t)) (orderedData A B b N)

ipra_subst orderedFiberTerm [subst_inst2, subst_permutedWord, subst_wordCode, subst_orderedData]

/-- The original ordered summand at a retained permutation of the fixed subset. -/
def orderedFiberBody : PTm 2 :=
  let d := sndT (var 1)
  orderedFiberTerm (fstT (var 1)) (fstT d) (fstT (sndT d)) (fstT (sndT (sndT d)))
    (sndT (sndT (sndT d))) (var 0)

private theorem ordered_fiber_at (A B b N s t : PTm n) :
    Γ ⊢[PRAAx] inst2 orderedFiberBody t (orderedFiberData A B b N s) ≐ orderedFiberTerm A B b N s t := by
  simp only [orderedFiberBody, inst2, subst_orderedFiberTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let d := orderedFiberData A B b N s
  have first : Γ ⊢[PRAAx] fstT d ≐ A := fst_pair _ _
  have inner : Γ ⊢[PRAAx] sndT d ≐ pairT B (pairT b (pairT N s)) := snd_pair _ _
  have rest := inner.sndE
  have tail := rest.sndE
  ipra_congr (orderedFiberTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [first, inner.fstE, rest.fstE, tail.fstE, tail.sndE, .eqRefl t] using [subst_orderedFiberTerm]

/-- The fiber summand is the original ordered summand of the composed word. -/
theorem ordered_fiber_body_at (A B b N s t : PTm n) :
    Γ ⊢[PRAAx] inst2 orderedFiberBody t (orderedFiberData A B b N s) ≐
      inst2 orderedBody (permutedWord b N s (wordCode N t)) (orderedData A B b N) :=
  ordered_fiber_at A B b N s t

/-- Sum the original ordered summand once for each permutation of a fixed subset word. -/
def orderedFiberSum (A B b N s : PTm n) : PTm n :=
  LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum orderedFiberBody (count N) (orderedFiberData A B b N s)

/-- The complete ordered fiber of this subset contributes the product of the two actual minor determinants. -/
theorem ordered_fiber_sum_eq (A B b N s : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] orderedFiberSum A B b N s ≐ qmul (scalarDet (selectedColumns A b N s) N)
      (scalarDet (rowMinor B (digitRows b N s) N) N) := by
  let d := scalarDet (selectedColumns A b N s) N
  have e : Γ ⊢[PRAAx] orderedFiberSum A B b N s ≐ qmul d (rightFiberSum B b N s) := by
    refine (LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ (multiplyBody rightFiberBody) _ _
      (pairT d (rightFiberData B b N s)) (.allI (.impI ?_))).eqTrans
      (sum_multiply rightFiberBody d (count N) (rightFiberData B b N s))
    let A' := Syn.shift A
    let B' := Syn.shift B
    let b' := Syn.shift b
    let N' := Syn.shift N
    let s' := Syn.shift s
    let t : PTm (n + 1) := var 0
    let Δ := lt t (count N') :: Γ.map Fm.shift
    let L := scalarDet (selectedColumns A' b' N' s') N'
    let w := wordCode N' t
    let u := permutedWord b' N' s' w
    let r := rightProduct B' b' N' u
    have ht : Δ ⊢[PRAAx] lt t (count N') := Prf.hyp0
    have point := (ordered_fiber_at (Γ := Δ) A' B' b' N' s' t).eqTrans
      (ordered_body_at A' B' b' N' u)
    have split := qmul_congr (left_columns_of_permuted_word A' b' N' s' t (Order.shift_one_le hb).wk ht)
      (.eqRefl r)
    have align := (qmul_congr (qmul_commutative (Γ := Δ) (signPoint N' w) L) (.eqRefl r)).eqTrans
      (qmul_associative L (signPoint N' w) r)
    have read := (multiply_body_at (Γ := Δ) rightFiberBody L t (rightFiberData B' b' N' s')).eqTrans
      (qmul_congr (.eqRefl _) (right_fiber_at B' b' N' s' t))
    simpa only [Δ, A', B', b', N', s', t, d, L, Syn.shift, subst_orderedFiberData, subst_pairT,
      subst_rightFiberData, subst_selectedColumns, subst_scalarDet, subst_count] using
      point.eqTrans (split.eqTrans (align.eqTrans read.eqSymm))
  exact e.eqTrans (qmul_congr (.eqRefl _) (right_fiber_sum_eq B b N s hb))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSignedFiber
