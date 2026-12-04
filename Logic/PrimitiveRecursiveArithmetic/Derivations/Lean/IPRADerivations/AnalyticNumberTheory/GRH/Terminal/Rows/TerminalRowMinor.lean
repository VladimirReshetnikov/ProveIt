import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowMultiplicity
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowGrouping
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantRowSelection
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantRepeatedRows

/-!
# Ordering a presented terminal row minor

The choice indexes actual rows of a Gaussian rational table. The bounded
rank map and its inverse read each chosen row in the other ordering.
Numerical row selection in both directions preserves whether the minor
vanishes.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinor

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode subst_recode recode_congr recode_canonical recode_eq)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet scalar_det_congr subst_scalarDet)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantRowSelection
  (selected selected_lookup selected_determinant_zero subst_selected)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantRepeatedRows
  (equalRows scalar_det_zero_of_ordered_equal_rows)
open LeanProofs.IPRA.Analysis.GaussianScalarColumnSelection (cell_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalValueEquality (equal_values_of_recode_equal)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (distinct subst_distinct range_at)
open TerminalRowRanks (rankVector subst_rankVector rank_tuple)
open TerminalRowOrdering (byRank subst_byRank entry_at_rank inverseRank subst_inverseRank inverse_rank_at)
open TerminalRowMultiplicity (digitRows subst_digitRows rankedWord ranked_word_rows rowBase rowLength choiceRows choiceBound)
open TerminalRowGrouping (distinctChoices distinct_choices_at represented representativePreimage represented_preimage)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def minorB : PTm 3 :=
  recode (cell (fstT (var 2)) (entry (sndT (var 2)) (var 0)) (var 1))

/-- Select the indicated rows and the first `N` columns of the presented table. -/
def rowSelectionTable (A P R N : PTm n) : PTm n := table minorB R N (pairT A P)

ipra_subst rowSelectionTable [subst_table, subst_pairT]

/-- The square cut with the indicated rows, taking the first `N` columns. -/
def rowMinor (A P N : PTm n) : PTm n := rowSelectionTable A P N N

ipra_subst rowMinor [subst_rowSelectionTable]

/-- A selected cell reads the actual row and column of the presented table. -/
theorem row_selection_at (A P : PTm n) {R N i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (rowSelectionTable A P R N) i j ≐ recode (cell A (entry P i) j) := by
  refine (table_lookup minorB R N (pairT A P) i j hi hj).eqTrans ?_
  simp only [minorB, subst_recode, subst_cell, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact recode_congr (cell_congr (fst_pair _ _) (entry_congr (snd_pair _ _) (.eqRefl _)) (.eqRefl _))

/-- A minor cell reads the actual selected row and column. -/
theorem row_minor_at (A P : PTm n) {N i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (rowMinor A P N) i j ≐ recode (cell A (entry P i) j) :=
  row_selection_at A P hi hj

/-- Selecting the same row at two positions makes the actual square minor vanish. -/
theorem row_minor_zero_of_duplicate (A P : PTm n) {N i j : PTm n}
    (hij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j N)
    (he : Γ ⊢[PRAAx] entry P i ≐ entry P j) :
    Γ ⊢[PRAAx] scalarDet (rowMinor A P N) N ≐ qzero := by
  refine scalar_det_zero_of_ordered_equal_rows _ _ i j hij hj (.allI (.impI ?_))
  let N' := Syn.shift N
  let Δ := lt (var 0) N' :: Γ.map Fm.shift
  have rowI : Δ ⊢[PRAAx] lt (Syn.shift i) N' :=
    (Order.shift_lt (lt_of_lt_of_le hij (le_of_lt hj))).wk
  have rowJ : Δ ⊢[PRAAx] lt (Syn.shift j) N' := (Order.shift_lt hj).wk
  have entries : Γ.map Fm.shift ⊢[PRAAx]
      entry (Syn.shift P) (Syn.shift i) ≐ entry (Syn.shift P) (Syn.shift j) := by
    simpa only [Fm.shift, Syn.shift, Fm.subst_eq, subst_entry] using he.shift
  have column : Δ ⊢[PRAAx] lt (var 0) N' := Prf.hyp0
  have left := row_minor_at (Syn.shift A) (Syn.shift P) rowI column
  have right := row_minor_at (Syn.shift A) (Syn.shift P) rowJ column
  have same := left.eqTrans
    ((recode_congr (cell_congr (.eqRefl _) entries.wk (.eqRefl _))).eqTrans right.eqSymm)
  simpa only [equalRows, N', Δ, Syn.shift, subst_rowMinor] using
    equal_values_of_recode_equal _ _ (recode_congr same)

/-- Nonvanishing of the actual selected minor certifies distinct row labels. -/
theorem distinct_of_minor_nonzero (A P N : PTm n)
    (hn : Γ ⊢[PRAAx] neg (scalarDet (rowMinor A P N) N ≐ qzero)) : Γ ⊢[PRAAx] distinct P N := by
  refine .allI (.impI (.allI (.impI (.impI ?_))))
  let N' := Syn.shift (Syn.shift N)
  let A' := Syn.shift (Syn.shift A)
  let P' := Syn.shift (Syn.shift P)
  let Δ := lt (var 0) (var 1) :: List.map Fm.shift (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift)
  have earlier : Δ ⊢[PRAAx] lt (var 0) (var 1) := Prf.hyp0
  have later : Δ ⊢[PRAAx] lt (var 1) N' :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift N) Prf.hyp0).wk
  have nonzero : Δ ⊢[PRAAx] neg (scalarDet (rowMinor A' P' N') N' ≐ qzero) := by
    simpa only [Δ, A', P', N', List.map_cons, neg, Fm.shift, Fm.subst_imp, Fm.subst_eq, Fm.subst_bot,
      Syn.shift, subst_scalarDet, subst_rowMinor, LeanProofs.IPRA.Analysis.GaussianRationalHorner.subst_qzero]
      using hn.shift.shift.wk.wk
  exact .impE nonzero.wk (row_minor_zero_of_duplicate A' P' earlier.wk later.wk Prf.hyp0.eqSymm)

private def rowMatches (f : PTm 2) (P Q N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    lt (inst2 f (var 0) (Syn.shift x)) (Syn.shift N) ⋏
      (entry (Syn.shift P) (inst2 f (var 0) (Syn.shift x)) ≐ entry (Syn.shift Q) (var 0)))

ipra_subst rowMatches [subst_inst2, subst_entry, Syn.subst_shift, Syn.shift_subst]

private theorem matches_at (f : PTm 2) {P Q N x i : PTm n}
    (h : Γ ⊢[PRAAx] rowMatches f P Q N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (inst2 f i x) N ⋏ (entry P (inst2 f i x) ≐ entry Q i) := by
  have all := Prf.allE i (show Γ ⊢[PRAAx] Fm.all _ from h)
  simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt, subst_inst2, subst_entry,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at all
  exact .impE all hi

private theorem selected_minor_at (f : PTm 2) (A : PTm n) {P Q N x i j : PTm n}
    (h : Γ ⊢[PRAAx] rowMatches f P Q N x) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (selected f (rowMinor A P N) N x) i j ≐ cell (rowMinor A Q N) i j := by
  have morph := matches_at f h hi
  let g := cell A (entry P (inst2 f i x)) j
  have once : Γ ⊢[PRAAx] recode (cell (rowMinor A P N) (inst2 f i x) j) ≐ recode g :=
    (recode_congr (row_minor_at A P morph.andE₁ hj)).eqTrans (recode_eq _ (recode_canonical g))
  exact (selected_lookup f (rowMinor A P N) N x i j hi hj morph.andE₁).eqTrans
    (once.eqTrans ((recode_congr (cell_congr (.eqRefl _) morph.andE₂ (.eqRefl _))).eqTrans
      (row_minor_at A Q hi hj).eqSymm))

private theorem selected_minor_det (f : PTm 2) (A P Q N x : PTm n)
    (h : Γ ⊢[PRAAx] rowMatches f P Q N x) :
    Γ ⊢[PRAAx] scalarDet (selected f (rowMinor A P N) N x) N ≐ scalarDet (rowMinor A Q N) N := by
  refine scalar_det_congr _ _ _ (.allI (.impI (.allI (.impI ?_))))
  let N' := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N' :: List.map Fm.shift (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift)
  have hr : Δ ⊢[PRAAx] lt (var 1) N' :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift N) Prf.hyp0).wk
  have hc : Δ ⊢[PRAAx] lt (var 0) N' := Prf.hyp0
  have hm : Δ ⊢[PRAAx] rowMatches f (Syn.shift (Syn.shift P)) (Syn.shift (Syn.shift Q)) N'
      (Syn.shift (Syn.shift x)) := by
    simpa only [Δ, N', List.map_cons, Fm.shift, Syn.shift, subst_rowMatches] using h.shift.shift.wk.wk
  have e := selected_minor_at f (Syn.shift (Syn.shift A)) hm hr hc
  simpa only [Δ, N', Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one, subst_selected, subst_rowMinor] using
    equal_values_of_recode_equal _ _ (recode_congr e)

private def forwardB : PTm 2 := entry (rankVector (fstT (var 1)) (sndT (var 1))) (var 0)
private def inverseB : PTm 2 := inverseRank (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem forward_at (P N i : PTm n) :
    Γ ⊢[PRAAx] inst2 forwardB i (pairT P N) ≐ entry (rankVector P N) i := by
  show Γ ⊢[PRAAx] Syn.subst ![i, pairT P N] forwardB ≐ _
  simp only [forwardB, subst_entry, subst_rankVector, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have vec : Γ ⊢[PRAAx] rankVector (fstT (pairT P N)) (sndT (pairT P N)) ≐ rankVector P N := by
    ipra_congr (rankVector (var 0) (var 1) : PTm 2) with [fst_pair P N, snd_pair P N] using [subst_rankVector]
  exact entry_congr vec (.eqRefl _)

private theorem inverse_at (P N i : PTm n) :
    Γ ⊢[PRAAx] inst2 inverseB i (pairT P N) ≐ inverseRank P N i := by
  show Γ ⊢[PRAAx] Syn.subst ![i, pairT P N] inverseB ≐ _
  simp only [inverseB, subst_inverseRank, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (inverseRank (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair P N, snd_pair P N, .eqRefl i] using [subst_inverseRank]

private theorem forward_matches {P N : PTm n} (h : Γ ⊢[PRAAx] distinct P N) :
    Γ ⊢[PRAAx] rowMatches forwardB (byRank P N) P N (pairT P N) := by
  refine .allI (.impI ?_)
  let P' := Syn.shift P
  let N' := Syn.shift N
  let Δ := lt (var 0) N' :: Γ.map Fm.shift
  have distinct' : Γ.map Fm.shift ⊢[PRAAx] distinct P' N' := by
    simpa only [P', N', Fm.shift, Syn.shift, subst_distinct] using h.shift
  have hi : Δ ⊢[PRAAx] lt (var 0) N' := Prf.hyp0
  have e := forward_at (Γ := Δ) P' N' (var 0)
  have ranks := rank_tuple (Γ := Δ) P' N' distinct'.wk
  have bound := range_at (rankVector P' N') N' (var 0) ranks.andE₂.andE₁ hi
  have read := entry_at_rank P' distinct'.wk hi
  simpa only [Δ, P', N', Syn.shift, subst_pairT, subst_byRank] using
    Prf.andI (lt_congr e.eqSymm (.eqRefl _) bound)
      ((entry_congr (.eqRefl _) e).eqTrans read)

private theorem inverse_matches {P N : PTm n} (h : Γ ⊢[PRAAx] distinct P N) :
    Γ ⊢[PRAAx] rowMatches inverseB P (byRank P N) N (pairT P N) := by
  refine .allI (.impI ?_)
  let P' := Syn.shift P
  let N' := Syn.shift N
  let Δ := lt (var 0) N' :: Γ.map Fm.shift
  have distinct' : Γ.map Fm.shift ⊢[PRAAx] distinct P' N' := by
    simpa only [P', N', Fm.shift, Syn.shift, subst_distinct] using h.shift
  have hi : Δ ⊢[PRAAx] lt (var 0) N' := Prf.hyp0
  have e := inverse_at (Γ := Δ) P' N' (var 0)
  have hit := inverse_rank_at P' distinct'.wk hi
  simpa only [Δ, P', N', Syn.shift, subst_pairT, subst_byRank] using
    Prf.andI (lt_congr e.eqSymm (.eqRefl _) hit.andE₁)
      ((entry_congr (.eqRefl _) e).eqTrans hit.andE₂)

/-- Sorting distinct selected rows preserves and reflects vanishing of their actual minor. -/
theorem row_minor_zero_iff_ranked (A P N : PTm n)
    (h : Γ ⊢[PRAAx] distinct P N) :
    Γ ⊢[PRAAx] Fm.iff (scalarDet (rowMinor A P N) N ≐ qzero)
      (scalarDet (rowMinor A (byRank P N) N) N ≐ qzero) := by
  have forward := selected_minor_det forwardB A (byRank P N) P N (pairT P N) (forward_matches h)
  have inverse := selected_minor_det inverseB A P (byRank P N) N (pairT P N) (inverse_matches h)
  exact .andI (.impI (inverse.wk.eqSymm.eqTrans (selected_determinant_zero inverseB _ N _ Prf.hyp0)))
    (.impI (forward.wk.eqSymm.eqTrans (selected_determinant_zero forwardB _ N _ Prf.hyp0)))

/-- The bounded rank word gives the same nonvanishing test as the original ordered word. -/
theorem row_minor_zero_iff_rank_word (A : PTm n) {b N a : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] distinct (digitRows b N a) N) :
    Γ ⊢[PRAAx] Fm.iff (scalarDet (rowMinor A (digitRows b N a) N) N ≐ qzero)
      (scalarDet (rowMinor A (digitRows b N (rankedWord b N a)) N) N ≐ qzero) := by
  have eq : Γ ⊢[PRAAx]
      scalarDet (rowMinor A (digitRows b N (rankedWord b N a)) N) N ≐
        scalarDet (rowMinor A (byRank (digitRows b N a) N) N) N := by
    ipra_congr (scalarDet (rowMinor (var 0) (var 1) (var 2)) (var 2) : PTm 3)
      with [.eqRefl A, ranked_word_rows hb h, .eqRefl N] using [subst_rowMinor, subst_scalarDet]
  have zeroIff := row_minor_zero_iff_ranked A (digitRows b N a) N h
  exact .andI (.impI (eq.wk.eqTrans (zeroIff.wk.iffMp Prf.hyp0)))
    (.impI (zeroIff.wk.iffMpr (eq.wk.eqSymm.eqTrans Prf.hyp0)))

/-- The primitive-recursive nonvanishing test for the actual minor. -/
def minorNonzeroBit (A P N : PTm n) : PTm n :=
  monus one (eqb (scalarDet (rowMinor A P N) N) qzero)

ipra_subst minorNonzeroBit [subst_eqb, subst_scalarDet, subst_rowMinor,
  LeanProofs.IPRA.Analysis.GaussianRationalHorner.subst_qzero]

/-- The nonvanishing bit recognizes a nonzero value of the actual minor determinant. -/
theorem minor_nonzero_reflection (A P N : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (minorNonzeroBit A P N ≐ one)
      (neg (scalarDet (rowMinor A P N) N ≐ qzero)) := by
  refine .andI (.impI (.impI ?_)) (.impI (Common.eqb_compl_one_of_ne Prf.hyp0))
  exact Foundations.BoundedReflection.one_ne_zero _
    (Prf.hyp1.eqSymm.eqTrans (Common.eqb_compl_zero_of_eq Prf.hyp0))

/-- Every active ordered word passes the actual determinant test. -/
def nonvanishingChoices (c : PTm 2) (A y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (choiceBound (Syn.shift y)) ⟶
    ((inst2 c (var 0) (Syn.shift y) ≐ zero) ⟶ .bot) ⟶
      ((scalarDet (rowMinor (Syn.shift A) (choiceRows (Syn.shift y) (var 0))
        (rowLength (Syn.shift y))) (rowLength (Syn.shift y)) ≐ qzero) ⟶ .bot))

ipra_subst nonvanishingChoices [subst_ap2, subst_fstT, subst_sndT, subst_inst2, subst_digitRows,
  subst_rowMinor, subst_scalarDet,
  LeanProofs.IPRA.Analysis.GaussianRationalHorner.subst_qzero, Syn.subst_shift, Syn.shift_subst]

private theorem nonvanishing_choice_at (c : PTm 2) {A y i : PTm n}
    (h : Γ ⊢[PRAAx] nonvanishingChoices c A y) (hi : Γ ⊢[PRAAx] lt i (choiceBound y))
    (active : Γ ⊢[PRAAx] neg (inst2 c i y ≐ zero)) :
    Γ ⊢[PRAAx] neg (scalarDet (rowMinor A (choiceRows y i) (rowLength y)) (rowLength y) ≐ qzero) := by
  have all := Prf.allE i (show Γ ⊢[PRAAx] Fm.all _ from h)
  simp only [Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_ap2, subst_inst2, subst_fstT,
    subst_sndT, subst_rowMinor, subst_digitRows, subst_scalarDet, LeanProofs.IPRA.Analysis.GaussianRationalHorner.subst_qzero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero] at all
  exact .impE (.impE all hi) active

/-- A nonzero minor for each active choice already certifies distinctness for each choice. -/
theorem distinct_choices_of_nonvanishing (c : PTm 2) {A y : PTm n}
    (hn : Γ ⊢[PRAAx] nonvanishingChoices c A y) : Γ ⊢[PRAAx] distinctChoices c y := by
  refine .allI (.impI (.impI ?_))
  have nonzero : Γ.map Fm.shift ⊢[PRAAx] nonvanishingChoices c (Syn.shift A) (Syn.shift y) := by
    simpa only [Fm.shift, Syn.shift, subst_nonvanishingChoices] using hn.shift
  exact distinct_of_minor_nonzero (Syn.shift A) _ _
    (nonvanishing_choice_at c nonzero.wk.wk Prf.hyp1 Prf.hyp0)

/-- Every representative retained by the grouped weight has a nonzero selected minor if
the active terminal selections are distinct and have nonzero minors. -/
theorem represented_minor_nonzero (c : PTm 2) {A y j : PTm n}
    (hb : Γ ⊢[PRAAx] le one (rowBase y)) (hd : Γ ⊢[PRAAx] distinctChoices c y)
    (hn : Γ ⊢[PRAAx] nonvanishingChoices c A y) (on : Γ ⊢[PRAAx] represented c y j ≐ one) :
    Γ ⊢[PRAAx] neg (scalarDet (rowMinor A (choiceRows y j) (rowLength y)) (rowLength y) ≐ qzero) := by
  let i := representativePreimage c y j
  have hit := represented_preimage c on
  have hdistinct := distinct_choices_at c hd hit.andE₁ hit.andE₂.andE₁
  have original := nonvanishing_choice_at c hn hit.andE₁ hit.andE₂.andE₁
  have ordered := row_minor_zero_iff_rank_word A hb hdistinct
  have conjugate : Γ ⊢[PRAAx]
      scalarDet (rowMinor A (choiceRows y (rankedWord (rowBase y) (rowLength y) i)) (rowLength y)) (rowLength y) ≐
        scalarDet (rowMinor A (choiceRows y j) (rowLength y)) (rowLength y) := by
    ipra_congr (scalarDet (rowMinor (var 0) (digitRows (var 1) (var 2) (var 3)) (var 2)) (var 2) : PTm 4)
      with [.eqRefl A, .eqRefl (rowBase y), .eqRefl (rowLength y), hit.andE₂.andE₂]
      using [subst_scalarDet, subst_rowMinor, subst_digitRows]
  exact .impI (.impE original.wk (ordered.wk.iffMpr (conjugate.wk.eqTrans Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinor
