import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingSelectedSpecialization
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingMinorAction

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

def dimension (c : PTm n) : PTm n := fstT (sndT c)
def height (c : PTm n) : PTm n := sndT (sndT c)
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

def columnValid (c : PTm n) : Fm PTm n :=
  selectionIn (scalarFields (fstT c) 2) (height c) (dimension c) ⋏
    selectionIn (scalarFields (fstT c) 3) (height c) (dimension c)

ipra_subst columnValid [subst_selectionIn, subst_scalarFields, subst_fstT, subst_dimension, subst_height]

/-- Each column selection is in range for its own original dimension. -/
def fillingValid (F d : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift d) ⟶ columnValid (entry (Syn.shift F) (var 0)))

ipra_subst fillingValid [subst_columnValid, subst_entry, subst_lt, Syn.subst_shift, Syn.shift_subst]

theorem valid_at (F d i : PTm n) (h : Γ ⊢[PRAAx] fillingValid F d) (hi : Γ ⊢[PRAAx] lt i d) :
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

private def pairedActionSummand (left right : PTm 3) : PTm 2 :=
  qmul (choiceProduct left (fstT (var 1)) (fstT (sndT (var 1))) (var 0) (sndT (sndT (var 1))))
    (choiceProduct right (fstT (var 1)) (fstT (sndT (var 1))) (var 0) (sndT (sndT (var 1))))

def actionSummand : PTm 2 := pairedActionSummand leftFillingTerm rightFillingTerm

/-- For each intermediate word, multiply the two original filling-action products. -/
def summedFillingAction (F d : PTm n) : PTm n :=
  gsum actionSummand (pw (fillingRadix F d) d) (tupleData (fillingRadix F d) d F)

private theorem paired_read (left right : PTm 3) (F d m u : PTm n) :
    Γ ⊢[PRAAx] inst2 (pairedActionSummand left right) u (tupleData m d F) ≐
      qmul (choiceProduct left m d u F) (choiceProduct right m d u F) := by
  change Γ ⊢[PRAAx] Syn.subst ![u, tupleData m d F] (pairedActionSummand left right) ≐ _
  simp only [pairedActionSummand, subst_choiceProduct, LeanProofs.IPRA.Analysis.GaussianRationalHorner.subst_qmul,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact qmul_congr
    (LeanProofs.IPRA.Analysis.GaussianRationalTupleExpansion.choice_product_congr _ (fst_pair _ _)
      (snd_pair _ _).fstE (.eqRefl _) (snd_pair _ _).sndE)
    (LeanProofs.IPRA.Analysis.GaussianRationalTupleExpansion.choice_product_congr _ (fst_pair _ _)
      (snd_pair _ _).fstE (.eqRefl _) (snd_pair _ _).sndE)

theorem separated_read (F d m u : PTm n) :
    Γ ⊢[PRAAx] inst2 actionSummand u (tupleData m d F) ≐
      qmul (choiceProduct leftFillingTerm m d u F) (choiceProduct rightFillingTerm m d u F) :=
  paired_read leftFillingTerm rightFillingTerm F d m u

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

section IdentityAction

open LeanProofs.IPRA.Analysis.GaussianScalarIdentityDeterminant (identityTable subst_identityTable)
open TerminalFillingIdentityMinor (selected_identity_minor selected_identity_product)
open TerminalWeylCoefficientSplit (identityMinor subst_identityMinor)

/-- The left matrix in every original column record is the literal identity. -/
def identityActions (F d : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶
    scalarFields (fstT (entry (Syn.shift F) (var 0))) 0 ≐ identityTable (dimension (entry (Syn.shift F) (var 0))))

ipra_subst identityActions [subst_scalarFields,subst_fstT,subst_entry,subst_identityTable,subst_dimension,
  Syn.subst_shift,Syn.shift_subst]

private theorem identity_action_at (F d i : PTm n)
    (h : Γ ⊢[PRAAx] identityActions F d) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] scalarFields (fstT (entry F i)) 0 ≐ identityTable (dimension (entry F i)) := by
  have gate : Γ ⊢[PRAAx] lt i d ⟶ scalarFields (fstT (entry F i)) 0 ≐ identityTable (dimension (entry F i)) := by
    simpa only [identityActions,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_scalarFields,subst_fstT,subst_entry,
      subst_identityTable,subst_dimension,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE i
  exact .impE gate hi

private def unactedMinor (c : PTm n) : PTm n :=
  scalarDet (minorTable (scalarFields (fstT c) 1) (scalarFields (fstT c) 2)
    (scalarFields (fstT c) 3) (dimension c) (height c)) (height c)

ipra_subst unactedMinor [subst_scalarDet,subst_minorTable,subst_scalarFields,subst_fstT,subst_dimension,subst_height]

private def unactedBody : PTm 2 := unactedMinor (entry (var 1) (var 0))

/-- The product of the selected minors of the original right matrices. -/
def originalFillingValue (F d : PTm n) : PTm n := qprod unactedBody d F

ipra_subst originalFillingValue [subst_qprod]

private theorem original_minor_at (F d i : PTm n) (ha : Γ ⊢[PRAAx] identityActions F d)
    (hv : Γ ⊢[PRAAx] fillingValid F d) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] inst2 productMinorBody i F ≐ inst2 unactedBody i F := by
  let c := entry F i
  have h : Γ ⊢[PRAAx] scalarFields (fstT c) 0 ≐ identityTable (dimension c) := identity_action_at F d i ha hi
  have gate := valid_at F d i hv hi
  have hm : Γ ⊢[PRAAx] columnProductMinor c ≐
      scalarDet (minorTable (rightMap (identityTable (dimension c)) (scalarFields (fstT c) 1)
        (dimension c) (dimension c) (dimension c))
        (scalarFields (fstT c) 2) (scalarFields (fstT c) 3) (dimension c) (height c)) (height c) := by
    unfold columnProductMinor
    ipra_congr (scalarDet (minorTable (rightMap (var 0) (var 1) (var 4) (var 4) (var 4))
      (var 2) (var 3) (var 4) (var 5)) (var 5) : PTm 6)
      with [h,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _]
  simp only [productMinorBody,unactedBody,inst2,subst_columnProductMinor,subst_unactedMinor,subst_entry,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold unactedMinor
  exact hm.eqTrans (selected_identity_product _ _ _ _ _ gate.andE₁ gate.andE₂)

/-- The literal all-column identity action preserves the original filling value. -/
theorem identity_action_value (F d : PTm n) (ha : Γ ⊢[PRAAx] identityActions F d)
    (hv : Γ ⊢[PRAAx] fillingValid F d) :
    Γ ⊢[PRAAx] fillingProduct F d ≐ originalFillingValue F d := by
  refine product_congr_bounded productMinorBody unactedBody d F F (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] identityActions (Syn.shift F) (Syn.shift d) := by
    simpa only [Δ,Fm.shift,Syn.shift,subst_identityActions] using ha.shift.wk
  have ht : Δ ⊢[PRAAx] fillingValid (Syn.shift F) (Syn.shift d) := by
    simpa only [Δ,Fm.shift,Syn.shift,subst_fillingValid] using hv.shift.wk
  exact original_minor_at (Syn.shift F) (Syn.shift d) (var 0) hs ht Prf.hyp0

/-- The left factor in a padded word uses the original products of identity minors. -/
def identityFactor (c u : PTm n) : PTm n :=
  select (retained c u) qzero
    (identityMinor (scalarFields (fstT c) 2) (digitRows (dimension c) (height c) u) (height c))

ipra_subst identityFactor [subst_select,subst_retained,subst_qzero,subst_identityMinor,subst_scalarFields,
  subst_fstT,subst_digitRows,subst_dimension,subst_height]

def identityFillingTerm : PTm 3 := identityFactor (entry (var 2) (var 0)) (var 1)

private theorem digit_selection (b h u : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] selectionIn (digitRows b h u) h b := by
  unfold selectionIn
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift h) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift h) := Prf.hyp0
  have read := TerminalRowMultiplicity.digit_rows_at (Γ := Δ) (Syn.shift b) (Syn.shift u) hi
  have bound := Foundations.FiniteSetExponential.dg_lt (Γ := Δ)
    (Common.pos_of_one_le (Order.shift_one_le hb)).wk (var 0) (Syn.shift u)
  simpa only [Δ,Syn.shift,subst_digitRows] using lt_congr read.eqSymm (.eqRefl _) bound

private theorem identity_factor_at (F d i u : PTm n) (ha : Γ ⊢[PRAAx] identityActions F d)
    (hv : Γ ⊢[PRAAx] fillingValid F d) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] inst3 leftFillingTerm i u F ≐ inst3 identityFillingTerm i u F := by
  rw [left_at]
  have body : inst3 identityFillingTerm i u F = identityFactor (entry F i) u := by
    simp only [identityFillingTerm,inst3,subst_identityFactor,subst_entry,Syn.subst_var,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  rw [body]
  let c := entry F i
  have h := identity_action_at F d i ha hi
  have valid := valid_at F d i hv hi
  refine .orE (zero_or_succ (height c)) ?_ ?_
  · have dimGate : (height c ≐ zero) :: Γ ⊢[PRAAx] selectionIn
        (digitRows (dimension c) (height c) u) (height c) (dimension c) := by
      unfold selectionIn
      refine .allI (.impI ?_)
      have h0 := (Prf.hyp0 : (height c ≐ zero) :: Γ ⊢[PRAAx] height c ≐ zero)
      let Δ := lt (var 0) (Syn.shift (height c)) :: ((height c ≐ zero) :: Γ).map Fm.shift
      have eq : Δ ⊢[PRAAx] Syn.shift (height c) ≐ zero := by
        simpa only [Δ,Fm.shift,Fm.subst_eq,Syn.shift,ConciseIPRA.PTm.subst_zero] using h0.shift.wk
      exact lt_zero_absurd _ (lt_congr (.eqRefl _) eq Prf.hyp0)
    exact identity_factor_finish c u h.wk valid.andE₁.wk dimGate
  · let Δ := (height c ≐ succ (pred (height c))) :: Γ
    have hzero : Δ ⊢[PRAAx] lt zero (height c) := lt_congr (.eqRefl _) Prf.hyp0.eqSymm (zero_lt_succ _)
    have pos := TerminalFillingMinorAction.selection_in_at valid.andE₁.wk hzero
    have hb : Δ ⊢[PRAAx] le one (dimension c) := lt_of_le_of_lt (zero_le _) pos
    exact identity_factor_finish c u h.wk valid.andE₁.wk (digit_selection _ _ _ hb)
where
  identity_factor_finish {n : ℕ} {Γ : List (Fm PTm n)} (c u : PTm n)
      (h : Γ ⊢[PRAAx] scalarFields (fstT c) 0 ≐ identityTable (dimension c))
      (hp : Γ ⊢[PRAAx] selectionIn (scalarFields (fstT c) 2) (height c) (dimension c))
      (hq : Γ ⊢[PRAAx] selectionIn (digitRows (dimension c) (height c) u) (height c) (dimension c)) :
      Γ ⊢[PRAAx] leftFactor c u ≐ identityFactor c u := by
    have e : Γ ⊢[PRAAx]
        scalarDet (minorTable (scalarFields (fstT c) 0) (scalarFields (fstT c) 2)
          (digitRows (dimension c) (height c) u) (dimension c) (height c)) (height c) ≐
        scalarDet (minorTable (identityTable (dimension c)) (scalarFields (fstT c) 2)
          (digitRows (dimension c) (height c) u) (dimension c) (height c)) (height c) := by
      ipra_congr (scalarDet (minorTable (var 0) (var 1) (var 2) (var 3) (var 4)) (var 4) : PTm 5)
        with [h,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _]
    unfold leftFactor identityFactor
    ipra_congr (select (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl _, .eqRefl _, e.eqTrans (selected_identity_minor _ _ _ _ hp hq)]

/-- Each original left filling factor is the padded product of the selected identity minors. -/
theorem identity_choice_product (F d u : PTm n) (ha : Γ ⊢[PRAAx] identityActions F d)
    (hv : Γ ⊢[PRAAx] fillingValid F d) :
    Γ ⊢[PRAAx] choiceProduct leftFillingTerm (fillingRadix F d) d u F ≐
      choiceProduct identityFillingTerm (fillingRadix F d) d u F := by
  let m := fillingRadix F d
  let D := choiceData m u F
  refine product_congr_bounded (choiceBody leftFillingTerm) (choiceBody identityFillingTerm) d D D
    (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift
  let F' := Syn.shift F
  let d' := Syn.shift d
  let m' := fillingRadix F' d'
  let u' := Syn.shift u
  let j := Foundations.RuntimePermutationWords.digit m' u' (var 0)
  have hs : Δ ⊢[PRAAx] identityActions F' d' := by
    simpa only [Δ,F',d',Fm.shift,Syn.shift,subst_identityActions] using ha.shift.wk
  have ht : Δ ⊢[PRAAx] fillingValid F' d' := by
    simpa only [Δ,F',d',Fm.shift,Syn.shift,subst_fillingValid] using hv.shift.wk
  have e := (choice_body_at (Γ := Δ) leftFillingTerm m' u' F' (var 0)).eqTrans
    ((identity_factor_at F' d' (var 0) j hs ht Prf.hyp0).eqTrans
      (choice_body_at identityFillingTerm m' u' F' (var 0)).eqSymm)
  simpa only [Δ,F',d',m',u',D,m,Syn.shift,subst_choiceData,subst_fillingRadix] using e

theorem identity_action_value_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (identityActions (var 0) (var 1) ⟶ fillingValid (var 0) (var 1) ⟶
      fillingProduct (var 0) (var 1) ≐ originalFillingValue (var 0) (var 1)) :=
  closeUniv 2 (.impI (.impI (identity_action_value _ _ Prf.hyp1 Prf.hyp0)))

open TerminalFillingSelectedSpecialization (selectLabels subst_selectLabels selected_specialization)
open TerminalFillingPolynomialMinor (scalarTable subst_scalarTable)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalar_fields_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)

/-- Store the full matrix of original variable labels and two selections. -/
def labelColumn (E P Q b h : PTm n) : PTm n := columnData E zero P Q b h

def selectedLabelColumn (c : PTm n) : PTm n :=
  TerminalFillingPolynomialProduct.column
    (selectLabels (scalarFields (fstT c) 0) (scalarFields (fstT c) 2) (scalarFields (fstT c) 3) (height c))
    (height c)

ipra_subst selectedLabelColumn [TerminalFillingPolynomialProduct.subst_column,subst_selectLabels,
  subst_scalarFields,subst_fstT,subst_height]

private def selectedLabelBody : PTm 2 := selectedLabelColumn (entry (var 1) (var 0))

/-- The original filling program's inputs, computed from the same column labels. -/
def selectedLabelColumns (F d : PTm n) : PTm n := sequence selectedLabelBody d F

ipra_subst selectedLabelColumns [subst_sequence]

theorem selected_label_column_at (F d i : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry (selectedLabelColumns F d) i ≐ selectedLabelColumn (entry F i) := by
  simpa only [selectedLabelColumns,selectedLabelBody,inst2,subst_selectedLabelColumn,subst_entry,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using sequence_decode selectedLabelBody hi (x := F)

private def evaluatedLabelColumn (c b z : PTm n) : PTm n :=
  columnData (identityTable (dimension c)) (scalarTable (scalarFields (fstT c) 0) b (dimension c) z)
    (scalarFields (fstT c) 2) (scalarFields (fstT c) 3) (dimension c) (height c)

ipra_subst evaluatedLabelColumn [subst_columnData,subst_identityTable,subst_scalarTable,
  subst_scalarFields,subst_fstT,subst_dimension,subst_height]

private def evaluatedLabelBody : PTm 2 :=
  evaluatedLabelColumn (entry (fstT (var 1)) (var 0)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

/-- The numerical identity action, compiled from a shared set of full variable labels. -/
def evaluatedLabelColumns (F b d z : PTm n) : PTm n :=
  sequence evaluatedLabelBody d (pairT F (pairT b z))

ipra_subst evaluatedLabelColumns [subst_sequence,subst_pairT]

private theorem evaluated_label_column_at (F b d z i : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry (evaluatedLabelColumns F b d z) i ≐ evaluatedLabelColumn (entry F i) b z := by
  refine (sequence_decode evaluatedLabelBody hi (x := pairT F (pairT b z))).eqTrans ?_
  simp only [evaluatedLabelBody,inst2,subst_evaluatedLabelColumn,subst_entry,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) F (pairT b z)
  ipra_congr (evaluatedLabelColumn (entry (var 0) (var 1)) (var 2) (var 3) : PTm 4)
    with [fst_pair F (pairT b z),.eqRefl i,tail.fstE,tail.sndE]

theorem evaluated_field_at (F b d z i : PTm n) (k : Fin 4) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] scalarFields (fstT (entry (evaluatedLabelColumns F b d z) i)) k ≐
      ![identityTable (dimension (entry F i)), scalarTable (scalarFields (fstT (entry F i)) 0) b
        (dimension (entry F i)) z, scalarFields (fstT (entry F i)) 2, scalarFields (fstT (entry F i)) 3] k := by
  let c := entry F i
  let A := identityTable (dimension c)
  let B := scalarTable (scalarFields (fstT c) 0) b (dimension c) z
  let P := scalarFields (fstT c) 2
  let Q := scalarFields (fstT c) 3
  have e := (congrFst (evaluated_label_column_at F b d z i hi)).eqTrans
    (fst_pair (scalarData A B P Q) (pairT (dimension c) (height c)))
  have q : Γ ⊢[PRAAx] scalarFields (fstT (entry (evaluatedLabelColumns F b d z) i)) k ≐ scalarFields (scalarData A B P Q) k := by
    ipra_congr (scalarFields (var 0) k : PTm 1) with [e]
  exact q.eqTrans (scalar_fields_at A B P Q k)

private theorem evaluated_shape_at (F b d z i : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] sndT (entry (evaluatedLabelColumns F b d z) i) ≐ pairT (dimension (entry F i)) (height (entry F i)) := by
  let c := entry F i
  exact (congrSnd (evaluated_label_column_at F b d z i hi)).eqTrans
    (snd_pair (scalarData (identityTable (dimension c)) (scalarTable (scalarFields (fstT c) 0) b (dimension c) z)
      (scalarFields (fstT c) 2) (scalarFields (fstT c) 3)) (pairT (dimension c) (height c)))

/-- The computed grid action uses the original identity matrix in every column. -/
theorem evaluated_labels_identity (F b d z : PTm n) :
    Γ ⊢[PRAAx] identityActions (evaluatedLabelColumns F b d z) d := by
  unfold identityActions
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift
  let F' := Syn.shift F
  let b' := Syn.shift b
  let d' := Syn.shift d
  let z' := Syn.shift z
  let i : PTm (n+1) := var 0
  have e := evaluated_field_at (Γ := Δ) F' b' d' z' i 0 Prf.hyp0
  have dt : Δ ⊢[PRAAx] dimension (entry (evaluatedLabelColumns F' b' d' z') i) ≐ dimension (entry F' i) :=
    (evaluated_shape_at (Γ := Δ) F' b' d' z' i Prf.hyp0).fstE
  have eq : Δ ⊢[PRAAx] identityTable (dimension (entry (evaluatedLabelColumns F' b' d' z') i)) ≐
      identityTable (dimension (entry F' i)) := by
    ipra_congr (identityTable (var 0) : PTm 1) with [dt]
  simpa only [Δ,F',b',d',z',i,Syn.shift,subst_evaluatedLabelColumns] using e.eqTrans eq.eqSymm

theorem selection_transport {P P' h h' b b' : PTm n}
    (p : Γ ⊢[PRAAx] P ≐ P') (a : Γ ⊢[PRAAx] h ≐ h') (bnd : Γ ⊢[PRAAx] b ≐ b')
    (hP : Γ ⊢[PRAAx] selectionIn P' h' b') : Γ ⊢[PRAAx] selectionIn P h b := by
  let φ : Fm PTm 3 := selectionIn (var 0) (var 1) (var 2)
  have agree : ∀ i : Fin 3, Γ ⊢[PRAAx] (![P',h',b'] : Fin 3 → PTm n) i ≐ (![P,h,b] : Fin 3 → PTm n) i := by
    intro i
    fin_cases i
    · exact p.eqSymm
    · exact a.eqSymm
    · exact bnd.eqSymm
  have good : Γ ⊢[PRAAx] φ.subst ![P',h',b'] := by
    simpa only [φ,subst_selectionIn,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using hP
  have e := Prf.eqSubst φ ![P',h',b'] ![P,h,b] agree good
  simpa only [φ,subst_selectionIn,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using e

/-- Compiling the scalar labels preserves all original index-range conditions. -/
theorem evaluated_labels_valid (F b d z : PTm n) (h : Γ ⊢[PRAAx] fillingValid F d) :
    Γ ⊢[PRAAx] fillingValid (evaluatedLabelColumns F b d z) d := by
  unfold fillingValid
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift
  let F' := Syn.shift F
  let b' := Syn.shift b
  let d' := Syn.shift d
  let z' := Syn.shift z
  let i : PTm (n+1) := var 0
  have hs : Δ ⊢[PRAAx] fillingValid F' d' := by
    simpa only [Δ,F',d',Fm.shift,Syn.shift,subst_fillingValid] using h.shift.wk
  have good := valid_at F' d' i hs Prf.hyp0
  have e := evaluated_shape_at (Γ := Δ) F' b' d' z' i Prf.hyp0
  have left := selection_transport (evaluated_field_at F' b' d' z' i 2 Prf.hyp0) e.sndE e.fstE good.andE₁
  have right := selection_transport (evaluated_field_at F' b' d' z' i 3 Prf.hyp0) e.sndE e.fstE good.andE₂
  have v : Δ ⊢[PRAAx] columnValid (entry (evaluatedLabelColumns F' b' d' z') i) := .andI left right
  simpa only [Δ,F',b',d',z',i,Syn.shift,subst_evaluatedLabelColumns] using v

private theorem column_product_read (A B P Q b h : PTm n) :
    Γ ⊢[PRAAx] columnProductMinor (columnData A B P Q b h) ≐
      scalarDet (minorTable (rightMap A B b b b) P Q b h) h := by
  have e := fst_pair (Γ := Γ) (scalarData A B P Q) (pairT b h)
  have d := snd_pair (Γ := Γ) (scalarData A B P Q) (pairT b h)
  have f (i : Fin 4) := by
    have fix : Γ ⊢[PRAAx] scalarFields (fstT (columnData A B P Q b h)) i ≐ scalarFields (scalarData A B P Q) i := by
      unfold columnData
      ipra_congr (scalarFields (var 0) i : PTm 1) with [e]
    exact fix.eqTrans (scalar_fields_at A B P Q i)
  unfold columnProductMinor dimension height columnData
  unfold columnData at f
  ipra_congr (scalarDet (minorTable (rightMap (var 0) (var 1) (var 4) (var 4) (var 4))
    (var 2) (var 3) (var 4) (var 5)) (var 5) : PTm 6)
    with [f 0,f 1,f 2,f 3,d.fstE,d.sndE]

private theorem identity_column_specialization (F b d z i : PTm n) (hv : Γ ⊢[PRAAx] fillingValid F d)
    (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] inst2 productMinorBody i (evaluatedLabelColumns F b d z) ≐
      inst2 TerminalFillingPolynomialProduct.scalarBody i (pairT (selectedLabelColumns F d) (pairT b z)) := by
  let c := entry F i
  let E := scalarFields (fstT c) 0
  let P := scalarFields (fstT c) 2
  let Q := scalarFields (fstT c) 3
  let N := dimension c
  let h := height c
  let B := scalarTable E b N z
  let E' := selectLabels E P Q h
  have rc := evaluated_label_column_at F b d z i hi
  have sc := selected_label_column_at F d i hi
  have range := valid_at F d i hv hi
  have left : Γ ⊢[PRAAx] inst2 productMinorBody i (evaluatedLabelColumns F b d z) ≐
      scalarDet (minorTable (rightMap (identityTable N) B N N N) P Q N h) h := by
    have step : Γ ⊢[PRAAx] columnProductMinor (entry (evaluatedLabelColumns F b d z) i) ≐
        columnProductMinor (evaluatedLabelColumn c b z) := by
      ipra_congr (columnProductMinor (var 0) : PTm 1) with [rc]
    simpa only [productMinorBody,inst2,subst_columnProductMinor,subst_entry,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one] using step.eqTrans (column_product_read (identityTable N) B P Q N h)
  have t := TerminalFillingPolynomialProduct.scalar_column_at (Γ := Γ) (selectedLabelColumns F d) b i z
  have k : Γ ⊢[PRAAx] scalarDet (scalarTable (fstT (entry (selectedLabelColumns F d) i)) b
        (sndT (entry (selectedLabelColumns F d) i)) z) (sndT (entry (selectedLabelColumns F d) i)) ≐
      scalarDet (scalarTable E' b h z) h := by
    have a := (congrFst sc).eqTrans (fst_pair E' h)
    have c := (congrSnd sc).eqTrans (snd_pair E' h)
    ipra_congr (scalarDet (scalarTable (var 0) (var 1) (var 2) (var 3)) (var 2) : PTm 4)
      with [a,.eqRefl b,c,.eqRefl z]
  exact left.eqTrans ((selected_identity_product B P Q N h range.andE₁ range.andE₂).eqTrans
    ((selected_specialization E P Q b N h z range.andE₁ range.andE₂).eqTrans (t.eqTrans k).eqSymm))

/-- Compiling full labels gives the exact scalar product used by the filling grid. -/
theorem evaluated_labels_value (F b d z : PTm n) (h : Γ ⊢[PRAAx] fillingValid F d) :
    Γ ⊢[PRAAx] fillingProduct (evaluatedLabelColumns F b d z) d ≐
      TerminalFillingPolynomialProduct.fillingValue (selectedLabelColumns F d) b d z := by
  refine product_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] fillingValid (Syn.shift F) (Syn.shift d) := by
    simpa only [Δ,Fm.shift,Syn.shift,subst_fillingValid] using h.shift.wk
  simpa only [Δ,Syn.shift,subst_evaluatedLabelColumns,subst_selectedLabelColumns,subst_pairT] using
    identity_column_specialization (Syn.shift F) (Syn.shift b) (Syn.shift d) (Syn.shift z) (var 0) hs Prf.hyp0

theorem evaluated_labels_value_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (fillingValid (var 0) (var 2) ⟶
      fillingProduct (evaluatedLabelColumns (var 0) (var 1) (var 2) (var 3)) (var 2) ≐
        TerminalFillingPolynomialProduct.fillingValue (selectedLabelColumns (var 0) (var 2))
          (var 1) (var 2) (var 3)) :=
  closeUniv 4 (.impI (evaluated_labels_value _ _ _ _ Prf.hyp0))

/-- The scalar Cauchy–Binet expansion with literal identity minors as its left factors. -/
def identityActionSum (F d : PTm n) : PTm n :=
  gsum (pairedActionSummand identityFillingTerm rightFillingTerm)
    (pw (fillingRadix F d) d) (tupleData (fillingRadix F d) d F)

/-- The computed specialization is its reverse expansion over the padded increasing words. -/
theorem evaluated_labels_identity_expansion (F b d z : PTm n) (h : Γ ⊢[PRAAx] fillingValid F d) :
    Γ ⊢[PRAAx] TerminalFillingPolynomialProduct.fillingValue (selectedLabelColumns F d) b d z ≐
      identityActionSum (evaluatedLabelColumns F b d z) d := by
  let A := evaluatedLabelColumns F b d z
  have valid := evaluated_labels_valid F b d z h
  have id := evaluated_labels_identity (Γ := Γ) F b d z
  refine (evaluated_labels_value F b d z h).eqSymm.eqTrans ((filling_action_mul A d valid).eqTrans ?_)
  unfold summedFillingAction identityActionSum
  refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let A' := Syn.shift A
  let d' := Syn.shift d
  let m' := fillingRadix A' d'
  let u : PTm (n+1) := var 0
  let Δ := lt u (Syn.shift (pw (fillingRadix A d) d)) :: Γ.map Fm.shift
  have ha : Δ ⊢[PRAAx] identityActions A' d' := by
    simpa only [Δ,A',d',Fm.shift,Syn.shift,subst_identityActions] using id.shift.wk
  have hv : Δ ⊢[PRAAx] fillingValid A' d' := by
    simpa only [Δ,A',d',Fm.shift,Syn.shift,subst_fillingValid] using valid.shift.wk
  have left := separated_read (Γ := Δ) A' d' m' u
  have right := paired_read (Γ := Δ) identityFillingTerm rightFillingTerm A' d' m' u
  simpa only [Δ,A',d',m',u,Syn.shift,subst_tupleData,subst_fillingRadix,pw,subst_ap2] using
    left.eqTrans ((qmul_congr (identity_choice_product A' d' u ha hv) (.eqRefl _)).eqTrans right.eqSymm)

theorem evaluated_labels_identity_expansion_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (fillingValid (var 0) (var 2) ⟶
      TerminalFillingPolynomialProduct.fillingValue (selectedLabelColumns (var 0) (var 2))
        (var 1) (var 2) (var 3) ≐
        identityActionSum (evaluatedLabelColumns (var 0) (var 1) (var 2) (var 3)) (var 2)) :=
  closeUniv 4 (.impI (evaluated_labels_identity_expansion _ _ _ _ Prf.hyp0))

/-- The padded filling index uses only the original dimensions and heights. -/
def sameColumnShape (F G d : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶
    (dimension (entry (Syn.shift F) (var 0)) ≐ dimension (entry (Syn.shift G) (var 0))) ⋏
    (height (entry (Syn.shift F) (var 0)) ≐ height (entry (Syn.shift G) (var 0))))

ipra_subst sameColumnShape [Syn.subst_shift,Syn.shift_subst,subst_dimension,subst_height,subst_entry]

theorem filling_radix_of_shape (F G d : PTm n) (h : Γ ⊢[PRAAx] sameColumnShape F G d) :
    Γ ⊢[PRAAx] fillingRadix F d ≐ fillingRadix G d := by
  refine congrSucc (sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_)))
  let F' := Syn.shift F
  let G' := Syn.shift G
  let d' := Syn.shift d
  let i : PTm (n+1) := var 0
  let Δ := lt i d' :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] (dimension (entry F' i) ≐ dimension (entry G' i)) ⋏
      (height (entry F' i) ≐ height (entry G' i)) := .impE h.allOpen.wk Prf.hyp0
  have eq : Δ ⊢[PRAAx] columnHorizon (entry F' i) ≐ columnHorizon (entry G' i) := by
    unfold columnHorizon
    exact Combinatorics.BinomialTheorem.congrPw hs.andE₁ hs.andE₂
  simpa only [Δ,F',G',d',i,horizonBody,inst2,subst_columnHorizon,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one] using eq

/-- The generated identity action uses the same padded index at every specialization. -/
theorem evaluated_labels_same_shape (F b d z : PTm n) :
    Γ ⊢[PRAAx] sameColumnShape (evaluatedLabelColumns F b d z) F d := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift
  let F' := Syn.shift F
  let b' := Syn.shift b
  let d' := Syn.shift d
  let z' := Syn.shift z
  let i : PTm (n+1) := var 0
  have e := evaluated_shape_at (Γ := Δ) F' b' d' z' i Prf.hyp0
  simpa only [Δ,F',b',d',z',i,Syn.shift,subst_evaluatedLabelColumns,dimension,height,
    subst_fstT,subst_sndT,subst_entry] using e.fstE.andI e.sndE

theorem evaluated_labels_radix (F b d z : PTm n) :
    Γ ⊢[PRAAx] fillingRadix (evaluatedLabelColumns F b d z) d ≐ fillingRadix F d :=
  filling_radix_of_shape _ _ _ (evaluated_labels_same_shape _ _ _ _)

theorem evaluated_labels_radix_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (fillingRadix (evaluatedLabelColumns (var 0) (var 1) (var 2) (var 3)) (var 2) ≐
      fillingRadix (var 0) (var 2)) :=
  closeUniv 4 (evaluated_labels_radix _ _ _ _)

open LeanProofs.IPRA.Foundations.BoundedReflection (allB all_fail all_cases all_elim)
open LeanProofs.IPRA.Search (mu)
open LeanProofs.IPRA.Analysis.GaussianRationalBlockSums
  (selectedPrefix maskedPrefix filtered_sum maskBody mask_zero mask_kept)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel sel_spec)
open LeanProofs.IPRA.Analysis.GaussianRationalProductAlgebra (product_zero_at)

private def retainedTerm : PTm 3 := retained (entry (var 2) (var 0)) (var 1)

private def retainedChoice (F d m u : PTm n) : PTm n :=
  allB (choiceBody retainedTerm) d (choiceData m u F)

ipra_subst retainedChoice [allB,subst_ap2,subst_choiceData]

private def wordMask : PTm 2 :=
  retainedChoice (sndT (sndT (var 1))) (fstT (sndT (var 1))) (fstT (var 1)) (var 0)

private theorem word_mask_at (F d m u : PTm n) :
    Γ ⊢[PRAAx] inst2 wordMask u (tupleData m d F) ≐ retainedChoice F d m u := by
  simp only [wordMask,tupleData,inst2,subst_retainedChoice,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) m (pairT d F)
  ipra_congr (retainedChoice (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [tail.sndE,tail.fstE,fst_pair m (pairT d F),.eqRefl u]

private theorem rejected_identity_summand (F d m u : PTm n)
    (h : Γ ⊢[PRAAx] inst2 wordMask u (tupleData m d F) ≐ zero) :
    Γ ⊢[PRAAx] inst2 (pairedActionSummand identityFillingTerm rightFillingTerm) u (tupleData m d F) ≐ qzero := by
  let x := choiceData m u F
  let c := mu (choiceBody retainedTerm) d x
  let digit := Foundations.RuntimePermutationWords.digit m u c
  have off := all_fail (choiceBody retainedTerm) ((word_mask_at F d m u).eqSymm.eqTrans h)
  have bitRead : inst3 retainedTerm c digit F = retained (entry F c) digit := by
    simp only [retainedTerm,inst3,subst_retained,subst_entry,Syn.subst_var,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  have bit := (choice_body_at (Γ := Γ) retainedTerm m u F c).eqSymm.eqTrans off.andE₂
  rw [bitRead] at bit
  have valRead : inst3 identityFillingTerm c digit F = identityFactor (entry F c) digit := by
    simp only [identityFillingTerm,inst3,subst_identityFactor,subst_entry,Syn.subst_var,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  have read := choice_body_at (Γ := Γ) identityFillingTerm m u F c
  rw [valRead] at read
  have termZero : Γ ⊢[PRAAx] inst2 (choiceBody identityFillingTerm) c x ≐ qzero :=
    read.eqTrans (select_zero _ _ _ bit)
  have prodZero := product_zero_at (choiceBody identityFillingTerm) d c x off.andE₁ termZero
  exact (paired_read identityFillingTerm rightFillingTerm F d m u).eqTrans
    ((qmul_congr prodZero (.eqRefl _)).eqTrans (qmul_zero_left _))

/-- Count only the retained increasing words, after excluding all padding. -/
def retainedFillingCount (F d : PTm n) : PTm n :=
  rank wordMask (pw (fillingRadix F d) d) (tupleData (fillingRadix F d) d F)

/-- Decode a retained ordinal into its original increasing word. -/
def retainedFillingWord (F d i : PTm n) : PTm n :=
  sel wordMask i (pw (fillingRadix F d) d) (tupleData (fillingRadix F d) d F)

ipra_subst retainedFillingCount [rank,pw,subst_ap2,subst_fillingRadix,subst_tupleData]
ipra_subst retainedFillingWord [Foundations.FilteredEnumerationCode.subst_sel,pw,
  subst_ap2,subst_fillingRadix,subst_tupleData]

theorem retained_filling_word_bound (F d i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount F d)) :
    Γ ⊢[PRAAx] lt (retainedFillingWord F d i) (pw (fillingRadix F d) d) :=
  (sel_spec wordMask hi).andE₁

/-- Every retained word specifies an in-range increasing row selection in each original column. -/
theorem retained_filling_column (F d i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount F d)) (hk : Γ ⊢[PRAAx] lt k d) :
    let c := entry F k
    let u := Foundations.RuntimePermutationWords.digit (fillingRadix F d) (retainedFillingWord F d i) k
    Γ ⊢[PRAAx] lt u (columnHorizon c) ⋏ increasingWordBit (dimension c) (height c) u ≐ one := by
  let m := fillingRadix F d
  let w := retainedFillingWord F d i
  let c := entry F k
  let u := Foundations.RuntimePermutationWords.digit m w k
  let data := choiceData m w F
  have nz := (sel_spec wordMask hi).andE₂.andE₁
  have yes : Γ ⊢[PRAAx] retainedChoice F d m w ≐ one := by
    refine .orE (all_cases (choiceBody retainedTerm) d data) ?_ Prf.hyp0
    exact .botE _ (.impE nz.wk ((word_mask_at F d m w).wk.eqTrans Prf.hyp0))
  have bit := Foundations.BoundedReflection.all_elim (choiceBody retainedTerm) yes hk
  have term : inst3 retainedTerm k u F = retained c u := by
    simp only [retainedTerm,inst3,subst_retained,subst_entry,Syn.subst_var,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,c]
  have read := choice_body_at (Γ := Γ) retainedTerm m w F k
  rw [term] at read
  have live : Γ ⊢[PRAAx] neg (retained c u ≐ zero) := .impI (.impE bit.wk (read.wk.eqTrans Prf.hyp0))
  refine .andI ?_ ?_
  · refine .orE (LeanProofs.IPRA.lt_or_le u (columnHorizon c)) Prf.hyp0 ?_
    exact .botE _ (.impE live.wk (mul_eq_zero_of_left (sg_le Prf.hyp0)))
  · refine .orE (increasing_rows_bit_cases (digitRows (dimension c) (height c) u) (height c)) ?_ Prf.hyp0
    exact .botE _ (.impE live.wk (mul_eq_zero_of_right Prf.hyp0))

/-- Data for reading a term of the compact sum at a retained ordinal. -/
def compactActionData (F d : PTm n) : PTm n :=
  let m := fillingRadix F d
  let p := tupleData m d F
  LeanProofs.IPRA.Analysis.GaussianRationalBlockSums.filteredData (pw m d) p p

ipra_subst compactActionData [LeanProofs.IPRA.Analysis.GaussianRationalBlockSums.subst_filteredData,
  pw,subst_ap2,subst_fillingRadix,subst_tupleData]

/-- The compact summand reads the original two factors at the retained word. -/
def compactActionBody : PTm 2 :=
  LeanProofs.IPRA.Analysis.GaussianRationalBlockSums.selectedBody wordMask
    (pairedActionSummand identityFillingTerm rightFillingTerm)

/-- The expansion folds over the computed compact list of retained words. -/
def compactIdentityActionSum (F d : PTm n) : PTm n :=
  gsum compactActionBody (retainedFillingCount F d) (compactActionData F d)

theorem compact_summand_at (F d i : PTm n) :
    let m := fillingRadix F d
    let w := retainedFillingWord F d i
    Γ ⊢[PRAAx] inst2 compactActionBody i (compactActionData F d) ≐
      qmul (choiceProduct identityFillingTerm m d w F) (choiceProduct rightFillingTerm m d w F) := by
  let m := fillingRadix F d
  let p := tupleData m d F
  let w := retainedFillingWord F d i
  exact (LeanProofs.IPRA.Analysis.GaussianRationalBlockSums.selected_body_at wordMask
    (pairedActionSummand identityFillingTerm rightFillingTerm) (pw m d) p p i).eqTrans
      (paired_read identityFillingTerm rightFillingTerm F d m w)

theorem identity_action_compact (F d : PTm n) :
    Γ ⊢[PRAAx] identityActionSum F d ≐ compactIdentityActionSum F d := by
  let f := pairedActionSummand identityFillingTerm rightFillingTerm
  let m := fillingRadix F d
  let L := pw m d
  let p := tupleData m d F
  have eq := filtered_sum (Γ := Γ) wordMask f L p p
  refine (LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded f (maskBody wordMask f) L p (pairT p p)
    (.allI (.impI ?_))).eqTrans eq.eqSymm
  let F' := Syn.shift F
  let d' := Syn.shift d
  let m' := fillingRadix F' d'
  let p' := tupleData m' d' F'
  let u : PTm (n+1) := var 0
  let Δ := lt u (Syn.shift L) :: Γ.map Fm.shift
  have e : Δ ⊢[PRAAx] inst2 f u p' ≐ inst2 (maskBody wordMask f) u (pairT p' p') := by
    refine .orE (eq_or_ne (inst2 wordMask u p') zero) ?_ ?_
    · exact (rejected_identity_summand F' d' m' u Prf.hyp0).eqTrans
        ((mask_zero wordMask f p' p' u Prf.hyp0).eqSymm)
    · exact (mask_kept wordMask f p' p' u Prf.hyp0).eqSymm
  simpa only [Δ,F',d',m',p',p,m,u,Syn.shift,subst_tupleData,subst_pairT,subst_fillingRadix] using e

theorem evaluated_labels_compact_expansion_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (fillingValid (var 0) (var 2) ⟶
      TerminalFillingPolynomialProduct.fillingValue (selectedLabelColumns (var 0) (var 2))
        (var 1) (var 2) (var 3) ≐
        compactIdentityActionSum (evaluatedLabelColumns (var 0) (var 1) (var 2) (var 3)) (var 2)) :=
  closeUniv 4 (.impI ((evaluated_labels_identity_expansion _ _ _ _ Prf.hyp0).eqTrans
    (identity_action_compact _ _)))

private theorem retained_bit_one (F d i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount F d)) (hk : Γ ⊢[PRAAx] lt k d) :
    let c := entry F k
    let u := Foundations.RuntimePermutationWords.digit (fillingRadix F d) (retainedFillingWord F d i) k
    Γ ⊢[PRAAx] retained c u ≐ one := by
  let live := retained_filling_column F d i k hi hk
  exact (congrMul (sg_lt live.andE₁) live.andE₂).eqTrans (one_mul _)

theorem compact_identity_minor_at (F d i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount F d)) (hk : Γ ⊢[PRAAx] lt k d) :
    let m := fillingRadix F d
    let w := retainedFillingWord F d i
    let c := entry F k
    let u := Foundations.RuntimePermutationWords.digit m w k
    Γ ⊢[PRAAx] inst2 (choiceBody identityFillingTerm) k (choiceData m w F) ≐
      identityMinor (scalarFields (fstT c) 2) (digitRows (dimension c) (height c) u) (height c) := by
  let m := fillingRadix F d
  let w := retainedFillingWord F d i
  let u := Foundations.RuntimePermutationWords.digit m w k
  have read := choice_body_at (Γ := Γ) identityFillingTerm m w F k
  have e : inst3 identityFillingTerm k u F = identityFactor (entry F k) u := by
    simp only [identityFillingTerm,inst3,subst_identityFactor,subst_entry,Syn.subst_var,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  rw [e] at read
  exact read.eqTrans (select_one _ _ _ (retained_bit_one F d i k hi hk))

theorem compact_right_minor_at (F d i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount F d)) (hk : Γ ⊢[PRAAx] lt k d) :
    let m := fillingRadix F d
    let w := retainedFillingWord F d i
    let c := entry F k
    let u := Foundations.RuntimePermutationWords.digit m w k
    Γ ⊢[PRAAx] inst2 (choiceBody rightFillingTerm) k (choiceData m w F) ≐
      scalarDet (minorTable (scalarFields (fstT c) 1) (digitRows (dimension c) (height c) u)
        (scalarFields (fstT c) 3) (dimension c) (height c)) (height c) := by
  let m := fillingRadix F d
  let w := retainedFillingWord F d i
  have read := choice_body_at (Γ := Γ) rightFillingTerm m w F k
  rw [right_at] at read
  exact read.eqTrans (select_one _ _ _ (retained_bit_one F d i k hi hk))

/-- Intermediate selected rows stay within the original ambient matrix. -/
theorem compact_rows_in_range (F d i k : PTm n) (hv : Γ ⊢[PRAAx] fillingValid F d)
    (hk : Γ ⊢[PRAAx] lt k d) :
    let c := entry F k
    let u := Foundations.RuntimePermutationWords.digit (fillingRadix F d) (retainedFillingWord F d i) k
    Γ ⊢[PRAAx] selectionIn (digitRows (dimension c) (height c) u) (height c) (dimension c) := by
  let c := entry F k
  let u := Foundations.RuntimePermutationWords.digit (fillingRadix F d) (retainedFillingWord F d i) k
  have valid := valid_at F d k hv hk
  refine .orE (zero_or_succ (height c)) ?_ ?_
  · unfold selectionIn
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift (height c)) :: ((height c ≐ zero) :: Γ).map Fm.shift
    have h0 := (Prf.hyp0 : (height c ≐ zero) :: Γ ⊢[PRAAx] height c ≐ zero)
    have eq : Δ ⊢[PRAAx] Syn.shift (height c) ≐ zero := by
      simpa only [Δ,Fm.shift,Fm.subst_eq,Syn.shift,ConciseIPRA.PTm.subst_zero] using h0.shift.wk
    exact lt_zero_absurd _ (lt_congr (.eqRefl _) eq Prf.hyp0)
  · let Δ := (height c ≐ succ (pred (height c))) :: Γ
    have hzero : Δ ⊢[PRAAx] lt zero (height c) :=
      lt_congr (.eqRefl _) Prf.hyp0.eqSymm (zero_lt_succ _)
    exact digit_selection (dimension c) (height c) u
      (lt_of_le_of_lt (zero_le _) (TerminalFillingMinorAction.selection_in_at valid.andE₁.wk hzero))

private theorem kept_choice_of_shape (F G d m u : PTm n) (h : Γ ⊢[PRAAx] sameColumnShape F G d) :
    Γ ⊢[PRAAx] retainedChoice F d m u ≐ retainedChoice G d m u := by
  unfold retainedChoice
  refine prod_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let F' := Syn.shift F
  let G' := Syn.shift G
  let d' := Syn.shift d
  let m' := Syn.shift m
  let u' := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i d' :: Γ.map Fm.shift
  let x := choiceData m' u' F'
  let y := choiceData m' u' G'
  let digit := Foundations.RuntimePermutationWords.digit m' u' i
  have hs : Δ ⊢[PRAAx] (dimension (entry F' i) ≐ dimension (entry G' i)) ⋏
      (height (entry F' i) ≐ height (entry G' i)) := .impE h.allOpen.wk Prf.hyp0
  have eq : Δ ⊢[PRAAx] retained (entry F' i) digit ≐ retained (entry G' i) digit := by
    have hz := Combinatorics.BinomialTheorem.congrPw hs.andE₁ hs.andE₂
    have iBit : Δ ⊢[PRAAx] increasingWordBit (dimension (entry F' i)) (height (entry F' i)) digit ≐
        increasingWordBit (dimension (entry G' i)) (height (entry G' i)) digit := by
      ipra_congr (increasingWordBit (var 0) (var 1) (var 2) : PTm 3)
        with [hs.andE₁,hs.andE₂,.eqRefl digit]
    exact congrMul (congrMonus (.eqRefl one) (congrMonus (.eqRefl one)
      (congrMonus hz (.eqRefl digit)))) iBit
  have read (L : PTm (n+1)) : inst3 retainedTerm i digit L = retained (entry L i) digit := by
    simp only [retainedTerm,inst3,subst_retained,subst_entry,Syn.subst_var,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  have a := choice_body_at (Γ := Δ) retainedTerm m' u' F' i
  have b := choice_body_at (Γ := Δ) retainedTerm m' u' G' i
  rw [read F'] at a
  rw [read G'] at b
  have k : Δ ⊢[PRAAx] inst2 (Foundations.BoundedReflection.sgB (choiceBody retainedTerm)) i x ≐
      inst2 (Foundations.BoundedReflection.sgB (choiceBody retainedTerm)) i y := by
    simp only [Foundations.BoundedReflection.inst2_sgB]
    ipra_congr (sg (var 0) : PTm 1) with [a.eqTrans (eq.eqTrans b.eqSymm)]
  simpa only [Δ,F',G',d',m',u',i,x,y,Syn.shift,subst_choiceData] using k

private theorem word_mask_of_shape (F G d m u : PTm n) (h : Γ ⊢[PRAAx] sameColumnShape F G d) :
    Γ ⊢[PRAAx] inst2 wordMask u (tupleData m d F) ≐ inst2 wordMask u (tupleData m d G) :=
  (word_mask_at F d m u).eqTrans ((kept_choice_of_shape F G d m u h).eqTrans (word_mask_at G d m u).eqSymm)

private theorem rank_of_word_shape (F G d m k : PTm n) (h : Γ ⊢[PRAAx] sameColumnShape F G d) :
    Γ ⊢[PRAAx] rank wordMask k (tupleData m d F) ≐ rank wordMask k (tupleData m d G) := by
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let F' := Syn.shift F
  let G' := Syn.shift G
  let d' := Syn.shift d
  let m' := Syn.shift m
  let Δ := lt (var 0) (Syn.shift k) :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] sameColumnShape F' G' d' := by
    simpa only [Δ,F',G',d',Fm.shift,Syn.shift,subst_sameColumnShape] using h.shift.wk
  have eq := word_mask_of_shape (Γ := Δ) F' G' d' m' (var 0) hs
  simp only [Syn.shift,subst_tupleData,Foundations.BoundedReflection.inst2_sgB]
  exact congrMonus (.eqRefl one) (congrMonus (.eqRefl one) eq)

/-- The compact enumeration count depends only on the original column shape. -/
theorem retained_count_of_shape (F G d : PTm n) (h : Γ ⊢[PRAAx] sameColumnShape F G d) :
    Γ ⊢[PRAAx] retainedFillingCount F d ≐ retainedFillingCount G d := by
  let m := fillingRadix F d
  let m' := fillingRadix G d
  unfold retainedFillingCount
  refine (rank_of_word_shape F G d m (pw m d) h).eqTrans ?_
  ipra_congr (rank wordMask (pw (var 0) (var 1)) (tupleData (var 0) (var 1) (var 2)) : PTm 3)
    with [filling_radix_of_shape F G d h,.eqRefl d,.eqRefl G]

/-- Different grid entries of the same column shape enumerate exactly the same retained words. -/
theorem retained_word_of_shape (F G d i : PTm n) (h : Γ ⊢[PRAAx] sameColumnShape F G d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount F d)) :
    Γ ⊢[PRAAx] retainedFillingWord F d i ≐ retainedFillingWord G d i := by
  let m := fillingRadix F d
  let L := pw m d
  let x := tupleData m d F
  let y := tupleData m d G
  let w := retainedFillingWord F d i
  have wf := sel_spec wordMask hi
  have hit : Γ ⊢[PRAAx] neg (inst2 wordMask w y ≐ zero) :=
    .impI (.impE wf.andE₂.andE₁.wk ((word_mask_of_shape F G d m w h).wk.eqTrans Prf.hyp0))
  have back := Foundations.FilteredEnumeration.sel_rank wordMask wf.andE₁ hit
  have er := (rank_of_word_shape F G d m w h).eqSymm.eqTrans wf.andE₂.andE₂
  have word : Γ ⊢[PRAAx] sel wordMask (rank wordMask w y) L y ≐ sel wordMask i L y := by
    ipra_congr (sel wordMask (var 0) (var 1) (var 2) : PTm 3) with [er,.eqRefl L,.eqRefl y]
  refine back.eqSymm.eqTrans (word.eqTrans ?_)
  unfold retainedFillingWord
  ipra_congr (sel wordMask (var 3) (pw (var 0) (var 1)) (tupleData (var 0) (var 1) (var 2)) : PTm 4)
    with [filling_radix_of_shape F G d h,.eqRefl d,.eqRefl G,.eqRefl i]

end IdentityAction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingProductAction
