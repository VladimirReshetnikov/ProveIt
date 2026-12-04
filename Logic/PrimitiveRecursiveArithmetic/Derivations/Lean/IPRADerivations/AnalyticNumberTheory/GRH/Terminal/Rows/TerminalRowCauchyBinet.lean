import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowOrderedReindex

/-!
# Rectangular Cauchy–Binet for the actual scalar determinant

The outer word scans the increasing selections of column and row
indices. The inner block is the retained permutation fiber of that
selection. Its contribution is the product of the two determinants.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowCauchyBinet

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero subst_qzero qmul subst_qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalBlockSums (blockBody block_body_at sum_blocks)
open LeanProofs.IPRA.Analysis.GaussianRationalFubini (zero_body_sum)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalarFields scalar_fields_at subst_scalarFields)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet subst_scalarDet constantTable)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr qadd_congr qzero_add)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteProduct (raw_one_left)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode_eq)
open LeanProofs.IPRA.Analysis.GaussianScalarRectangularDeterminant
  (selectedColumns subst_selectedColumns rectangularProduct subst_rectangularProduct
    orderedBody orderedData subst_orderedData orderedSum determinant_ordered_sum)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select select_one select_zero subst_select)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count)
open TerminalRowFiberWords (permutedWord subst_permutedWord)
open TerminalRowIncreasing (increasingWordBit subst_increasingWordBit increasingRows
  increasing_rows_bit_cases increasing_word_bit_reflection)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open TerminalRowMinor (rowMinor subst_rowMinor)
open TerminalRowFiberGrid (gridBound gridChoice gridIndex subst_gridIndex gridOrdinal gridSubset grid_index_decode grid_choice_kept)
open TerminalRowSignedFiber (orderedFiberSum orderedFiberBody orderedFiberData subst_orderedFiberData
  ordered_fiber_body_at ordered_fiber_sum_eq)
open TerminalRowOrderedReindex (weightedGridBody weighted_grid_kept weighted_grid_skipped ordered_sum_eq_grid)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def groupedTerm (A B b N s : PTm n) : PTm n :=
  select (increasingWordBit b N s) qzero
    (qmul (scalarDet (selectedColumns A b N s) N) (scalarDet (rowMinor B (digitRows b N s) N) N))

ipra_subst groupedTerm [subst_select, subst_increasingWordBit, subst_qzero, subst_qmul, subst_scalarDet,
  subst_selectedColumns, subst_rowMinor, subst_digitRows]

/-- The product of the selected left and right minors, retained only on increasing words. -/
def groupedBody : PTm 2 :=
  groupedTerm (scalarFields (var 1) 0) (scalarFields (var 1) 1)
    (scalarFields (var 1) 3) (scalarFields (var 1) 2) (var 0)

private theorem grouped_at (A B b N s : PTm n) :
    Γ ⊢[PRAAx] inst2 groupedBody s (orderedData A B b N) ≐ groupedTerm A B b N s := by
  simp only [groupedBody, inst2, subst_groupedTerm, subst_scalarFields, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, orderedData]
  ipra_congr (groupedTerm (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [scalar_fields_at A B N b 0, scalar_fields_at A B N b 1, scalar_fields_at A B N b 3,
      scalar_fields_at A B N b 2, .eqRefl s] using [subst_groupedTerm]

/-- Sum one actual minor product for every increasing choice of indices. -/
def groupedSum (A B b N : PTm n) : PTm n :=
  LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum groupedBody (pw b N) (orderedData A B b N)

ipra_subst groupedSum [LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.subst_sum, pw, subst_ap2, subst_orderedData]

/-- An increasing word contributes the selected left and right minor determinants. -/
theorem grouped_body_kept (A B b N s : PTm n)
    (h : Γ ⊢[PRAAx] increasingWordBit b N s ≐ one) :
    Γ ⊢[PRAAx] inst2 groupedBody s (orderedData A B b N) ≐
      qmul (scalarDet (selectedColumns A b N s) N) (scalarDet (rowMinor B (digitRows b N s) N) N) :=
  (grouped_at A B b N s).eqTrans (select_one _ _ _ h)

/-- A word that fails the increasing test contributes zero. -/
theorem grouped_body_skipped (A B b N s : PTm n)
    (h : Γ ⊢[PRAAx] increasingWordBit b N s ≐ zero) :
    Γ ⊢[PRAAx] inst2 groupedBody s (orderedData A B b N) ≐ qzero :=
  (grouped_at A B b N s).eqTrans (select_zero _ _ _ h)

private theorem weighted_grid_block_term (A B b N s t : PTm n) (ht : Γ ⊢[PRAAx] lt t (count N)) :
    Γ ⊢[PRAAx] inst2 (offB weightedGridBody) t (pairT (count N * s) (orderedData A B b N)) ≐
      select (increasingWordBit b N s) qzero (inst2 orderedFiberBody t (orderedFiberData A B b N s)) := by
  let v := gridIndex N s t
  have decode := grid_index_decode N s t ht
  have incEq : Γ ⊢[PRAAx] increasingWordBit b N (gridSubset N v) ≐ increasingWordBit b N s := by
    ipra_congr (increasingWordBit (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl b, .eqRefl N, decode.andE₁] using [subst_increasingWordBit]
  refine (inst2_offB_pair weightedGridBody t (count N * s) (orderedData A B b N)).eqTrans ?_
  refine .orE (increasing_rows_bit_cases (digitRows b N s) N) ?_ ?_
  · exact (weighted_grid_skipped A B b N v (incEq.wk.eqTrans Prf.hyp0)).eqTrans
      (select_zero _ _ _ Prf.hyp0).eqSymm
  · have wEq : (increasingWordBit b N s ≐ one) :: Γ ⊢[PRAAx] wordCode N (gridOrdinal N v) ≐ wordCode N t := by
      ipra_congr (wordCode (var 0) (var 1) : PTm 2)
        with [.eqRefl N, decode.andE₂.wk] using [subst_wordCode]
    have uEq : (increasingWordBit b N s ≐ one) :: Γ ⊢[PRAAx] permutedWord b N (gridSubset N v) (wordCode N (gridOrdinal N v)) ≐
        permutedWord b N s (wordCode N t) := by
      ipra_congr (permutedWord (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl b, .eqRefl N, decode.andE₁.wk, wEq] using [subst_permutedWord]
    have on : (increasingWordBit b N s ≐ one) :: Γ ⊢[PRAAx] increasingWordBit b N (gridSubset N v) ≐ one :=
      incEq.wk.eqTrans Prf.hyp0
    exact (weighted_grid_kept A B b N v on).eqTrans
      ((congrInst2 orderedBody ((grid_choice_kept b N v on).eqTrans uEq) (.eqRefl _)).eqTrans
        ((ordered_fiber_body_at A B b N s t).eqSymm.eqTrans (select_one _ _ _ Prf.hyp0).eqSymm))

private theorem weighted_grid_block_eq (A B b N s : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] inst2 (blockBody weightedGridBody) s (pairT (count N) (orderedData A B b N)) ≐
      inst2 groupedBody s (orderedData A B b N) := by
  refine (block_body_at weightedGridBody (count N) s (orderedData A B b N)).eqTrans ?_
  let bit := increasingWordBit b N s
  refine .orE (increasing_rows_bit_cases (digitRows b N s) N) ?_ ?_
  · let Δ := (bit ≐ zero) :: Γ
    have off : Δ ⊢[PRAAx] bit ≐ zero := Prf.hyp0
    have zeroBlock : Δ ⊢[PRAAx] LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum
        (offB weightedGridBody) (count N) (pairT (count N * s) (orderedData A B b N)) ≐ qzero := by
      refine (LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ (qzero : PTm 2) _ _ (zero : PTm n)
        (.allI (.impI ?_))).eqTrans (zero_body_sum _ _)
      let Θ := lt (var 0) (count (Syn.shift N)) :: Δ.map Fm.shift
      have notInc : Θ ⊢[PRAAx] increasingWordBit (Syn.shift b) (Syn.shift N) (Syn.shift s) ≐ zero := by
        simpa only [bit, Fm.shift, Fm.subst_eq, Syn.shift, subst_increasingWordBit, ConciseIPRA.PTm.subst_zero] using off.shift.wk
      have term := weighted_grid_block_term (Γ := Θ) (Syn.shift A) (Syn.shift B) (Syn.shift b)
        (Syn.shift N) (Syn.shift s) (var 0) Prf.hyp0
      simpa only [Θ, Syn.shift, subst_pairT, subst_count, PTm.subst_mul, subst_orderedData, inst2, subst_qzero]
        using term.eqTrans (select_zero _ _ _ notInc)
    exact zeroBlock.eqTrans ((grouped_at A B b N s).eqTrans (select_zero _ _ _ off)).eqSymm
  · let Δ := (bit ≐ one) :: Γ
    have on : Δ ⊢[PRAAx] bit ≐ one := Prf.hyp0
    have blockEq : Δ ⊢[PRAAx] LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum
        (offB weightedGridBody) (count N) (pairT (count N * s) (orderedData A B b N)) ≐
        orderedFiberSum A B b N s := by
      refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _
        (.allI (.impI ?_))
      let Θ := lt (var 0) (count (Syn.shift N)) :: Δ.map Fm.shift
      have inc : Θ ⊢[PRAAx] increasingWordBit (Syn.shift b) (Syn.shift N) (Syn.shift s) ≐ one := by
        simpa only [bit, one, Fm.shift, Fm.subst_eq, Syn.shift, subst_increasingWordBit,
          ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using on.shift.wk
      have term := weighted_grid_block_term (Γ := Θ) (Syn.shift A) (Syn.shift B) (Syn.shift b)
        (Syn.shift N) (Syn.shift s) (var 0) Prf.hyp0
      simpa only [Θ, Syn.shift, subst_pairT, subst_count, PTm.subst_mul, subst_orderedData,
        subst_orderedFiberData] using term.eqTrans (select_one _ _ _ inc)
    exact blockEq.eqTrans ((ordered_fiber_sum_eq A B b N s hb.wk).eqTrans
      ((grouped_at A B b N s).eqTrans (select_one _ _ _ on)).eqSymm)

/-- The actual rectangular product determinant is its sum over increasing minors. -/
theorem rectangular_cauchy_binet (A B b N : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] scalarDet (rectangularProduct A B b N) N ≐ groupedSum A B b N := by
  refine (determinant_ordered_sum A B b N).eqTrans ((ordered_sum_eq_grid A B b N hb).eqTrans ?_)
  refine (sum_blocks weightedGridBody (count N) (pw b N) (orderedData A B b N)).eqTrans ?_
  refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _
    (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift (pw b N)) :: Γ.map Fm.shift
  simpa only [Δ, Syn.shift, subst_pairT, subst_count, subst_orderedData] using
    weighted_grid_block_eq (Γ := Δ) (Syn.shift A) (Syn.shift B) (Syn.shift b) (Syn.shift N)
      (var 0) (Order.shift_one_le hb).wk

private theorem empty_scalar_det (A : PTm n) : Γ ⊢[PRAAx] scalarDet A zero ≐ qone :=
  LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant.empty_evaluation (constantTable A zero) zero qzero

private theorem empty_column_grouped_sum (A B b : PTm n) : Γ ⊢[PRAAx] groupedSum A B b zero ≐ qone := by
  let x := orderedData A B b zero
  have inc : Γ ⊢[PRAAx] increasingRows (digitRows b zero zero) zero := by
    refine .allI (.impI ?_)
    simp only [Syn.shift, ConciseIPRA.PTm.subst_zero]
    exact .botE _ (lt_irrefl _ _ (lt_of_le_of_lt (zero_le _) Prf.hyp0))
  have kept := (increasing_word_bit_reflection b zero zero).iffMpr inc
  have product : Γ ⊢[PRAAx] qmul (scalarDet (selectedColumns A b zero zero) zero)
      (scalarDet (rowMinor B (digitRows b zero zero) zero) zero) ≐ qone :=
    (qmul_congr (empty_scalar_det (selectedColumns A b zero zero))
    (empty_scalar_det (rowMinor B (digitRows b zero zero) zero))).eqTrans
      ((raw_one_left qone).eqTrans (recode_eq qone qone_canonical))
  have term := (grouped_body_kept A B b zero zero kept).eqTrans product
  exact (LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_index_congr groupedBody
    (pw_zero b) (.eqRefl x)).eqTrans
    ((LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_succ groupedBody zero x).eqTrans
      ((qadd_congr (LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_zero groupedBody x) term).eqTrans
        (qzero_add qone qone_canonical)))

private theorem zero_base_ordered_eq_grouped (A B b N : PTm n) (hb : Γ ⊢[PRAAx] b ≐ zero)
    (hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) :
    Γ ⊢[PRAAx] orderedSum A B b N ≐ groupedSum A B b N := by
  let x := orderedData A B b N
  have cutoff := (congrAp2 powF hN hb).eqTrans ((pw_succ zero (pred N)).eqTrans (mul_zero _))
  have left := (LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_index_congr orderedBody cutoff
    (.eqRefl x)).eqTrans (LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_zero orderedBody x)
  have right := (LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_index_congr groupedBody cutoff
    (.eqRefl x)).eqTrans (LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_zero groupedBody x)
  exact left.eqTrans right.eqSymm

/-- Rectangular Cauchy–Binet, including both zero dimensions. -/
theorem rectangular_cauchy_binet_all (A B b N : PTm n) :
    Γ ⊢[PRAAx] scalarDet (rectangularProduct A B b N) N ≐ groupedSum A B b N := by
  refine .orE (zero_or_succ b) ?_ ?_
  · have h0 : (b ≐ zero) :: Γ ⊢[PRAAx] b ≐ zero := Prf.hyp0
    refine .orE (zero_or_succ N) ?_ ?_
    · have hn : (N ≐ zero) :: (b ≐ zero) :: Γ ⊢[PRAAx] N ≐ zero := Prf.hyp0
      have left : (N ≐ zero) :: (b ≐ zero) :: Γ ⊢[PRAAx] scalarDet (rectangularProduct A B b N) N ≐
          scalarDet (rectangularProduct A B b zero) zero := by
        ipra_congr (scalarDet (rectangularProduct (var 0) (var 1) (var 2) (var 3)) (var 3) : PTm 4)
          with [.eqRefl A, .eqRefl B, .eqRefl b, hn] using [subst_rectangularProduct, subst_scalarDet]
      have right : (N ≐ zero) :: (b ≐ zero) :: Γ ⊢[PRAAx] groupedSum A B b N ≐ groupedSum A B b zero := by
        ipra_congr (groupedSum (var 0) (var 1) (var 2) (var 3) : PTm 4)
          with [.eqRefl A, .eqRefl B, .eqRefl b, hn] using [subst_groupedSum]
      exact left.eqTrans ((empty_scalar_det _).eqTrans ((empty_column_grouped_sum A B b).eqSymm.eqTrans right.eqSymm))
    · exact (determinant_ordered_sum A B b N).eqTrans (zero_base_ordered_eq_grouped A B b N h0.wk Prf.hyp0)
  · exact rectangular_cauchy_binet A B b N
      (le_congr (.eqRefl _) Prf.hyp0.eqSymm (Common.one_le_succ _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowCauchyBinet
