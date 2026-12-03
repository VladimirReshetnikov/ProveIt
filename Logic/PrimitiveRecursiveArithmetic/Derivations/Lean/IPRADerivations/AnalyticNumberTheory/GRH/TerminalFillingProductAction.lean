import IPRADerivations.AnalyticNumberTheory.GRH.TerminalFillingMinorAction

/-!
# The product of column actions in a coded tensor filling

Each column retains its own numerical rank, height, and selected rows.
The common choice radix is computed from the individual horizons. Terms
introduced by the padding are zero.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingProductAction

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero subst_qzero qmul subst_qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums
  (scalarData scalarFields subst_scalarData subst_scalarFields)
open LeanProofs.IPRA.Analysis.GaussianScalarRectangularDeterminant (orderedData subst_orderedData)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet subst_scalarDet)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap subst_rightMap)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (subst_sum sum_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded)
open LeanProofs.IPRA.Analysis.GaussianRationalTupleExpansion (rowProduct tupleSum expansion_total choiceBody choiceData subst_choiceData choiceProduct
    choice_body_at tupleBody tupleData tuple_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalFubini (row subst_row rowBody rowSumBody row_entry row_sum_at row_succ)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left)
open LeanProofs.IPRA.Analysis.GaussianReciprocalHorner (qadd_zero_right)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_one select_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open TerminalRowMinor (rowSelectionTable subst_rowSelectionTable)
open TerminalRowCauchyBinet (groupedBody groupedSum grouped_body_skipped)
open TerminalRowIncreasing (increasingWordBit subst_increasingWordBit increasing_rows_bit_cases)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open TerminalFillingMinorAction (columnSelectionTable subst_columnSelectionTable minorTable subst_minorTable
  selectionIn subst_selectionIn minor_product minor_product_summand)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "gsum" => LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum

/-- One column records its two action matrices, its two index sequences,
and the original matrix dimension and column height. -/
def columnData (A B P Q b h : PTm n) : PTm n := pairT (scalarData A B P Q) (pairT b h)

ipra_subst columnData [subst_pairT, subst_scalarData]

private def dimension (c : PTm n) : PTm n := fstT (sndT c)
private def height (c : PTm n) : PTm n := sndT (sndT c)
def columnHorizon (c : PTm n) : PTm n := pw (dimension c) (height c)

ipra_subst dimension [subst_fstT, subst_sndT]
ipra_subst height [subst_sndT]
ipra_subst columnHorizon [pw, subst_ap2, subst_dimension, subst_height]

private def leftTable (c : PTm n) : PTm n :=
  rowSelectionTable (scalarFields (fstT c) 0) (scalarFields (fstT c) 2) (height c) (dimension c)

private def rightTable (c : PTm n) : PTm n :=
  columnSelectionTable (scalarFields (fstT c) 1) (scalarFields (fstT c) 3) (dimension c) (height c)

private def termsData (c : PTm n) : PTm n := orderedData (leftTable c) (rightTable c) (dimension c) (height c)

ipra_subst leftTable [subst_rowSelectionTable, subst_scalarFields, subst_fstT, subst_dimension, subst_height]
ipra_subst rightTable [subst_columnSelectionTable, subst_scalarFields, subst_fstT, subst_dimension, subst_height]
ipra_subst termsData [subst_leftTable, subst_rightTable, subst_orderedData, subst_dimension, subst_height]

private def columnProductMinor (c : PTm n) : PTm n :=
  scalarDet (minorTable (rightMap (scalarFields (fstT c) 0) (scalarFields (fstT c) 1)
      (dimension c) (dimension c) (dimension c))
    (scalarFields (fstT c) 2) (scalarFields (fstT c) 3) (dimension c) (height c)) (height c)

ipra_subst columnProductMinor [subst_scalarDet, subst_minorTable, subst_rightMap, subst_scalarFields,
  subst_fstT, subst_dimension, subst_height]

private def columnValid (c : PTm n) : Fm PTm n :=
  selectionIn (scalarFields (fstT c) 2) (height c) (dimension c) ⋏
    selectionIn (scalarFields (fstT c) 3) (height c) (dimension c)

ipra_subst columnValid [subst_selectionIn, subst_scalarFields, subst_fstT, subst_dimension, subst_height]

/-- Each column selection is in range for its own original dimension. -/
def fillingValid (F d : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift d) ⟶ columnValid (entry (Syn.shift F) (var 0)))

ipra_subst fillingValid [subst_columnValid, subst_entry, subst_lt, Syn.subst_shift, Syn.shift_subst]

private theorem valid_at (F d i : PTm n) (h : Γ ⊢[PRAAx] fillingValid F d) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] columnValid (entry F i) := by
  have gate : Γ ⊢[PRAAx] lt i d ⟶ columnValid (entry F i) := by
    simpa only [fillingValid, Fm.subst_imp, subst_lt, subst_columnValid, subst_entry,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE i
  exact .impE gate hi

private def horizonBody : PTm 2 := columnHorizon (entry (var 1) (var 0))

/-- A common radix whose extra options are padding, computed from the original columns. -/
def fillingRadix (F d : PTm n) : PTm n := succ (ap2 (sumF horizonBody) d F)

ipra_subst fillingRadix [ConciseIPRA.PTm.subst_succ, subst_ap2]

theorem column_horizon_le_radix (F d i : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] le (columnHorizon (entry F i)) (fillingRadix F d) := by
  have h := term_le_sum horizonBody (x := F) hi
  exact le_trans (by simpa only [horizonBody, inst2, subst_columnHorizon, subst_entry, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one] using h)
    (le_succ_self (ap2 (sumF horizonBody) d F))

private def paddedTerm (c u : PTm n) : PTm n :=
  select (sg (monus (columnHorizon c) u)) qzero (inst2 groupedBody u (termsData c))

ipra_subst paddedTerm [subst_select, sg, subst_ap1, PTm.subst_monus, subst_columnHorizon, subst_qzero, subst_inst2, subst_termsData]

/-- At a given column and candidate word, read the proper minor product or zero padding. -/
def fillingTerm : PTm 3 := paddedTerm (entry (var 2) (var 0)) (var 1)

theorem filling_term_at (F i u : PTm n) :
    inst3 fillingTerm i u F = paddedTerm (entry F i) u := by
  simp only [fillingTerm, inst3, subst_paddedTerm, subst_entry, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem term_inside (F i u : PTm n) (h : Γ ⊢[PRAAx] lt u (columnHorizon (entry F i))) :
    Γ ⊢[PRAAx] inst3 fillingTerm i u F ≐ inst2 groupedBody u (termsData (entry F i)) := by
  rw [filling_term_at]
  exact select_one _ _ _ (sg_lt h)

private theorem term_outside (F i u : PTm n) (h : Γ ⊢[PRAAx] le (columnHorizon (entry F i)) u) :
    Γ ⊢[PRAAx] inst3 fillingTerm i u F ≐ qzero := by
  rw [filling_term_at]
  exact select_zero _ _ _ (sg_le h)

private theorem row_at_horizon (F i : PTm n) :
    Γ ⊢[PRAAx] row fillingTerm i (columnHorizon (entry F i)) F ≐
      gsum groupedBody (columnHorizon (entry F i)) (termsData (entry F i)) := by
  refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (columnHorizon (entry (Syn.shift F) (Syn.shift i))) :: Γ.map Fm.shift
  have e := (row_entry (Γ := Δ) fillingTerm (Syn.shift i) (var 0) (Syn.shift F)).eqTrans
    (term_inside (Syn.shift F) (Syn.shift i) (var 0) Prf.hyp0)
  simpa only [Δ, Syn.shift, subst_columnHorizon, subst_entry, subst_termsData, subst_pairT] using e

private def tailLaw (F i N k : PTm n) : Fm PTm n :=
  row fillingTerm i (N+k) F ≐ row fillingTerm i N F

ipra_subst tailLaw [subst_row, PTm.subst_add]

private theorem padded_row (F i M : PTm n) (hM : Γ ⊢[PRAAx] le (columnHorizon (entry F i)) M) :
    Γ ⊢[PRAAx] row fillingTerm i M F ≐ row fillingTerm i (columnHorizon (entry F i)) F := by
  let N := columnHorizon (entry F i)
  let F' := Syn.shift F
  let i' := Syn.shift i
  let N' := columnHorizon (entry F' i')
  have all : Γ ⊢[PRAAx] .all (tailLaw F' i' N' (var 0)) := by
    ipra_qfind [subst_tailLaw, F', i', N', subst_columnHorizon, subst_entry]
    · change Γ ⊢[PRAAx] row fillingTerm i (N+zero) F ≐ row fillingTerm i N F
      unfold row
      exact LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_index_congr _ (add_zero _) (.eqRefl _)
    · let Δ := tailLaw F' i' N' (var 0) :: Γ.map Fm.shift
      have e : Δ ⊢[PRAAx] row fillingTerm i' (N'+succ (var 0)) F' ≐
          row fillingTerm i' (succ (N'+var 0)) F' :=
        LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_index_congr _ (add_succ _ _) (.eqRefl _)
      have vanish := term_outside (Γ := Δ) F' i' (N'+var 0) (le_add_right _ _)
      have prior : Δ ⊢[PRAAx] tailLaw F' i' N' (var 0) := Prf.hyp0
      have canon : Δ ⊢[PRAAx] LeanProofs.IPRA.Analysis.GaussianRationalHorner.canonical (row fillingTerm i' N' F') :=
        sum_canonical _ _ _
      exact e.eqTrans ((row_succ _ _ _ _).eqTrans ((qadd_congr prior vanish).eqTrans (qadd_zero_right _ canon)))
  let k := monus M N
  have cut : Γ ⊢[PRAAx] N+k ≐ M := eq_add_of_le hM |>.eqSymm
  have value : Γ ⊢[PRAAx] tailLaw F i N k := by
    simpa only [F', i', N', N, subst_tailLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
      subst_columnHorizon, subst_entry] using all.allE k
  exact (LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_index_congr _ cut.eqSymm (.eqRefl _)).eqTrans value

private def retained (c u : PTm n) : PTm n :=
  sg (monus (columnHorizon c) u) * increasingWordBit (dimension c) (height c) u

ipra_subst retained [sg, subst_ap1, PTm.subst_mul, PTm.subst_monus, subst_columnHorizon,
  subst_increasingWordBit, subst_dimension, subst_height]

private def leftFactor (c u : PTm n) : PTm n :=
  select (retained c u) qzero
    (scalarDet (minorTable (scalarFields (fstT c) 0) (scalarFields (fstT c) 2)
      (digitRows (dimension c) (height c) u) (dimension c) (height c)) (height c))

private def rightFactor (c u : PTm n) : PTm n :=
  select (retained c u) qzero
    (scalarDet (minorTable (scalarFields (fstT c) 1) (digitRows (dimension c) (height c) u)
      (scalarFields (fstT c) 3) (dimension c) (height c)) (height c))

ipra_subst leftFactor [subst_select, subst_retained, subst_qzero, subst_scalarDet, subst_minorTable,
  subst_scalarFields, subst_fstT, subst_digitRows, subst_dimension, subst_height]
ipra_subst rightFactor [subst_select, subst_retained, subst_qzero, subst_scalarDet, subst_minorTable,
  subst_scalarFields, subst_fstT, subst_digitRows, subst_dimension, subst_height]

private theorem term_split (F d i u : PTm n) (h : Γ ⊢[PRAAx] fillingValid F d) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] inst3 fillingTerm i u F ≐ qmul (leftFactor (entry F i) u) (rightFactor (entry F i) u) := by
  let c := entry F i
  let valid := valid_at F d i h hi
  refine .orE (LeanProofs.IPRA.lt_or_le u (columnHorizon c)) ?_ ?_
  · let Δ := lt u (columnHorizon c) :: Γ
    have inside := term_inside (Γ := Δ) F i u Prf.hyp0
    have insideBit := sg_lt (Γ := Δ) (a := u) (b := columnHorizon c) Prf.hyp0
    let bit := increasingWordBit (dimension c) (height c) u
    refine .orE (increasing_rows_bit_cases (digitRows (dimension c) (height c) u) (height c)) ?_ ?_
    · have off : (bit ≐ zero) :: Δ ⊢[PRAAx] retained c u ≐ zero := mul_eq_zero_of_right Prf.hyp0
      exact (inside.wk.eqTrans (grouped_body_skipped _ _ _ _ u Prf.hyp0)).eqTrans
        ((qmul_congr (select_zero _ _ _ off) (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm
    · have on : (bit ≐ one) :: Δ ⊢[PRAAx] retained c u ≐ one :=
        (congrMul insideBit.wk Prf.hyp0).eqTrans (one_mul one)
      have e := minor_product_summand (Γ := (bit ≐ one) :: Δ) (scalarFields (fstT c) 0) (scalarFields (fstT c) 1)
        (scalarFields (fstT c) 2) (scalarFields (fstT c) 3) (dimension c) (height c) u (valid.andE₁.wk.wk) Prf.hyp0
      exact (inside.wk.eqTrans e).eqTrans (qmul_congr (select_one _ _ _ on) (select_one _ _ _ on)).eqSymm
  · have off : le (columnHorizon c) u :: Γ ⊢[PRAAx] retained c u ≐ zero :=
      mul_eq_zero_of_left (sg_le Prf.hyp0)
    exact (term_outside F i u Prf.hyp0).eqTrans
      ((qmul_congr (select_zero _ _ _ off) (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm

/-- The selected minor of the first action at a numerical column choice. -/
def leftFillingTerm : PTm 3 := leftFactor (entry (var 2) (var 0)) (var 1)

/-- The matching selected minor of the second action. -/
def rightFillingTerm : PTm 3 := rightFactor (entry (var 2) (var 0)) (var 1)

private theorem left_at (F i u : PTm n) : inst3 leftFillingTerm i u F = leftFactor (entry F i) u := by
  simp only [leftFillingTerm, inst3, subst_leftFactor, subst_entry, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem right_at (F i u : PTm n) : inst3 rightFillingTerm i u F = rightFactor (entry F i) u := by
  simp only [rightFillingTerm, inst3, subst_rightFactor, subst_entry, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private def productMinorBody : PTm 2 := columnProductMinor (entry (var 1) (var 0))

/-- Evaluate the product of the selected minors of the literal action products. -/
def fillingProduct (F d : PTm n) : PTm n := qprod productMinorBody d F

/-- The sum over all intermediate column-choice words, using the computed radix. -/
def fillingActionSum (F d : PTm n) : PTm n := tupleSum fillingTerm (fillingRadix F d) d F

private theorem column_expand (F d i : PTm n) (h : Γ ⊢[PRAAx] fillingValid F d)
    (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] inst2 productMinorBody i F ≐ row fillingTerm i (fillingRadix F d) F := by
  let c := entry F i
  have valid := valid_at F d i h hi
  have expand : Γ ⊢[PRAAx] columnProductMinor c ≐ groupedSum (leftTable c) (rightTable c) (dimension c) (height c) :=
    minor_product _ _ _ _ _ _ valid.andE₁ valid.andE₂
  have hTerm : inst2 productMinorBody i F = columnProductMinor c := by
    simp only [productMinorBody, inst2, c, subst_columnProductMinor, subst_entry, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hTerm]
  exact expand.eqTrans ((padded_row F i (fillingRadix F d) (column_horizon_le_radix F d i hi)).eqTrans
    (row_at_horizon F i)).eqSymm

/-- The literal product of selected minors equals its sum over intermediate fillings. -/
theorem filling_product_action (F d : PTm n) (h : Γ ⊢[PRAAx] fillingValid F d) :
    Γ ⊢[PRAAx] fillingProduct F d ≐ fillingActionSum F d := by
  refine (product_congr_bounded productMinorBody (rowSumBody fillingTerm) d F (pairT (fillingRadix F d) F)
    (.allI (.impI ?_))).eqTrans (expansion_total _ _ _ _)
  let Δ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift
  have valid : Δ ⊢[PRAAx] fillingValid (Syn.shift F) (Syn.shift d) := by
    simpa only [Δ, Fm.shift, Syn.shift, subst_fillingValid] using h.shift.wk
  have e := (column_expand (Γ := Δ) (Syn.shift F) (Syn.shift d) (var 0) valid Prf.hyp0).eqTrans
    (row_sum_at fillingTerm (var 0) (fillingRadix (Syn.shift F) (Syn.shift d)) (Syn.shift F)).eqSymm
  simpa only [Δ, Syn.shift, subst_pairT, subst_fillingRadix] using e

theorem filling_product_action_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (fillingValid (var 0) (var 1) ⟶ fillingProduct (var 0) (var 1) ≐ fillingActionSum (var 0) (var 1)) :=
  closeUniv 2 (.impI (filling_product_action _ _ Prf.hyp0))

open LeanProofs.IPRA.Analysis.GaussianRationalProductAlgebra (multiplyBody multiply_body_at product_multiply)
open LeanProofs.IPRA.Analysis.GaussianRationalTupleExpansion (subst_choiceProduct subst_tupleData)

private theorem factors_of_word (F d m u : PTm n) (h : Γ ⊢[PRAAx] fillingValid F d) :
    Γ ⊢[PRAAx] choiceProduct fillingTerm m d u F ≐
      qmul (choiceProduct leftFillingTerm m d u F) (choiceProduct rightFillingTerm m d u F) := by
  let L := choiceBody leftFillingTerm
  let R := choiceBody rightFillingTerm
  let data := choiceData m u F
  refine (product_congr_bounded (choiceBody fillingTerm) (multiplyBody L R) d data data
    (.allI (.impI ?_))).eqTrans (product_multiply _ _ _ _)
  let Δ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift
  let F' := Syn.shift F
  let m' := Syn.shift m
  let u' := Syn.shift u
  let a := Foundations.RuntimePermutationWords.digit m' u' (var 0)
  have valid : Δ ⊢[PRAAx] fillingValid F' (Syn.shift d) := by
    simpa only [Δ, F', Fm.shift, Syn.shift, subst_fillingValid] using h.shift.wk
  have l := choice_body_at (Γ := Δ) leftFillingTerm m' u' F' (var 0)
  have r := choice_body_at (Γ := Δ) rightFillingTerm m' u' F' (var 0)
  rw [left_at] at l
  rw [right_at] at r
  have e := (choice_body_at (Γ := Δ) fillingTerm m' u' F' (var 0)).eqTrans
    ((term_split F' (Syn.shift d) (var 0) a valid Prf.hyp0).eqTrans (qmul_congr l.eqSymm r.eqSymm))
  simpa only [Δ, F', m', u', L, R, data, Syn.shift, subst_choiceData, multiply_body_at] using e

private def actionSummand : PTm 2 :=
  qmul (choiceProduct leftFillingTerm (fstT (var 1)) (fstT (sndT (var 1))) (var 0) (sndT (sndT (var 1))))
    (choiceProduct rightFillingTerm (fstT (var 1)) (fstT (sndT (var 1))) (var 0) (sndT (sndT (var 1))))

/-- For each intermediate word, multiply the two original filling-action products. -/
def summedFillingAction (F d : PTm n) : PTm n :=
  gsum actionSummand (pw (fillingRadix F d) d) (tupleData (fillingRadix F d) d F)

private theorem separated_read (F d m u : PTm n) :
    Γ ⊢[PRAAx] inst2 actionSummand u (tupleData m d F) ≐
      qmul (choiceProduct leftFillingTerm m d u F) (choiceProduct rightFillingTerm m d u F) := by
  change Γ ⊢[PRAAx] Syn.subst ![u, tupleData m d F] actionSummand ≐ _
  simp only [actionSummand, subst_choiceProduct, LeanProofs.IPRA.Analysis.GaussianRationalHorner.subst_qmul,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact qmul_congr
    (LeanProofs.IPRA.Analysis.GaussianRationalTupleExpansion.choice_product_congr _ (fst_pair _ _)
      (snd_pair _ _).fstE (.eqRefl _) (snd_pair _ _).sndE)
    (LeanProofs.IPRA.Analysis.GaussianRationalTupleExpansion.choice_product_congr _ (fst_pair _ _)
      (snd_pair _ _).fstE (.eqRefl _) (snd_pair _ _).sndE)

/-- Finite tensor action multiplicativity, over the literal products and summand codes. -/
theorem filling_action_mul (F d : PTm n) (h : Γ ⊢[PRAAx] fillingValid F d) :
    Γ ⊢[PRAAx] fillingProduct F d ≐ summedFillingAction F d := by
  let m := fillingRadix F d
  refine (filling_product_action F d h).eqTrans ?_
  refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded (tupleBody fillingTerm)
    actionSummand (pw m d) (tupleData m d F) (tupleData m d F) (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift (pw m d)) :: Γ.map Fm.shift
  have valid : Δ ⊢[PRAAx] fillingValid (Syn.shift F) (Syn.shift d) := by
    simpa only [Δ, Fm.shift, Syn.shift, subst_fillingValid] using h.shift.wk
  have e := (tuple_body_at (Γ := Δ) fillingTerm (Syn.shift m) (Syn.shift d) (Syn.shift F) (var 0)).eqTrans
    ((factors_of_word (Syn.shift F) (Syn.shift d) (Syn.shift m) (var 0) valid).eqTrans
      (separated_read (Syn.shift F) (Syn.shift d) (Syn.shift m) (var 0)).eqSymm)
  simpa only [Δ, Syn.shift, subst_tupleData] using e

theorem filling_action_mul_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (fillingValid (var 0) (var 1) ⟶ fillingProduct (var 0) (var 1) ≐ summedFillingAction (var 0) (var 1)) :=
  closeUniv 2 (.impI (filling_action_mul _ _ Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingProductAction
