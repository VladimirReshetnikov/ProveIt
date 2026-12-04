import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingProductAction
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingGridReverse

/-!
# Grid expansion from Cauchy–Binet factors

A grid cell supplies the original numerical column actions, their
range conditions and the matching left and right filling factors.
Cauchy–Binet then proves the entry of the reverse action on the
literal grid table. The comparison is between individual products
of minors, before either scalar sum is computed.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingActionGrid

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarData scalar_body_at)
open GaussianRationalTupleExpansion (choiceProduct subst_choiceProduct tupleData subst_tupleData)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left qmul_recode_right)
open GaussianTranslatedNonconstant (recode subst_recode recode_congr)
open TerminalFillingProductAction
  (fillingRadix subst_fillingRadix fillingValid subst_fillingValid leftFillingTerm rightFillingTerm
    summedFillingAction actionSummand separated_read fillingProduct filling_action_mul)
open TerminalFillingGridReverse (gridExpansion)
open TerminalFillingPolynomialRows (commonHorizon)
open TerminalFillingPaddedCoefficients (fillingGrid)
open TerminalWeylCoefficientSplit (coefficientAgreement equalRow)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original common padded word count of the presented action. -/
def actionSize (F d : PTm n) : PTm n := pw (fillingRadix F d) d

ipra_subst actionSize [pw,subst_ap2,subst_fillingRadix]

private def factorEqual (t : PTm 3) (F d u q : PTm n) : Fm PTm n :=
  recode (choiceProduct t (fillingRadix F d) d u F) ≐ recode q

ipra_subst factorEqual [subst_recode,subst_choiceProduct,subst_fillingRadix]

/-- Each actual summand has the two entries supplied by the row and grid column. -/
def entryFactors (S V F d R i j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift R) ⟶
    (factorEqual leftFillingTerm (Syn.shift F) (Syn.shift d) (var 0) (cell (Syn.shift S) (Syn.shift i) (var 0)) ⋏
      factorEqual rightFillingTerm (Syn.shift F) (Syn.shift d) (var 0) (cell (Syn.shift V) (var 0) (Syn.shift j))))

ipra_subst entryFactors [Syn.subst_shift,Syn.shift_subst,subst_factorEqual,subst_cell]

private theorem factors_at (S V F d R i j u : PTm n)
    (h : Γ ⊢[PRAAx] entryFactors S V F d R i j) (hu : Γ ⊢[PRAAx] lt u R) :
    Γ ⊢[PRAAx] factorEqual leftFillingTerm F d u (cell S i u) ⋏
      factorEqual rightFillingTerm F d u (cell V u j) := by
  have step : Γ ⊢[PRAAx] lt u R ⟶ (factorEqual leftFillingTerm F d u (cell S i u) ⋏
      factorEqual rightFillingTerm F d u (cell V u j)) := by
    simpa only [entryFactors,Fm.subst_imp,Fm.subst_and,subst_lt,subst_factorEqual,subst_cell,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift] using h.allE u
  exact .impE step hu

/-- Cauchy–Binet identifies the actual action product with the row-column dot. -/
theorem product_dot_of_factors (S V F d R i j : PTm n) (h : Γ ⊢[PRAAx] fillingValid F d)
    (hr : Γ ⊢[PRAAx] actionSize F d ≐ R)
    (he : Γ ⊢[PRAAx] entryFactors S V F d R i j) :
    Γ ⊢[PRAAx] fillingProduct F d ≐ scalarDot S V R i j := by
  let K := fillingRadix F d
  refine (filling_action_mul F d h).eqTrans ?_
  unfold summedFillingAction scalarDot
  refine (GaussianRationalFiniteSum.sum_index_congr actionSummand hr (.eqRefl _)).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let S' := Syn.shift S
  let V' := Syn.shift V
  let F' := Syn.shift F
  let d' := Syn.shift d
  let R' := Syn.shift R
  let i' := Syn.shift i
  let j' := Syn.shift j
  let K' := fillingRadix F' d'
  let u : PTm (n+1) := var 0
  let Δ := lt u R' :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] entryFactors S' V' F' d' R' i' j' := by
    simpa only [Δ,S',V',F',d',R',i',j',Fm.shift,Syn.shift,subst_entryFactors] using he.shift.wk
  have factors := factors_at (Γ := Δ) S' V' F' d' R' i' j' u hs Prf.hyp0
  have eq := (separated_read (Γ := Δ) F' d' K' u).eqTrans
    ((qmul_recode_left _ _).eqSymm.eqTrans ((qmul_recode_right _ _).eqSymm.eqTrans
      ((qmul_congr factors.andE₁ factors.andE₂).eqTrans
        ((qmul_recode_right _ _).eqTrans (qmul_recode_left _ _)))))
  simpa only [Δ,S',V',F',d',R',i',j',K',u,K,Syn.shift,subst_tupleData,subst_fillingRadix,subst_scalarData] using
    eq.eqTrans (scalar_body_at (Γ := Δ) S' V' i' j' u).eqSymm

/-- One literal grid entry is a presented action product with matched summands. -/
def pointPresentation (S V B F d R i j : PTm n) : Fm PTm n :=
  fillingValid F d ⋏ ((actionSize F d ≐ R) ⋏
    (entryFactors S V F d R i j ⋏ (recode (fillingProduct F d) ≐ recode (cell B i j))))

ipra_subst pointPresentation [subst_fillingValid,subst_actionSize,subst_entryFactors,subst_recode,
  subst_cell,fillingProduct,GaussianRationalFiniteProduct.subst_qprod]

private def gridRow (S V B A d R L i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift L) ⟶
    pointPresentation (Syn.shift S) (Syn.shift V) (Syn.shift B)
      (cell (Syn.shift A) (Syn.shift i) (var 0)) (Syn.shift d) (Syn.shift R) (Syn.shift i) (var 0))

/-- Each cell of the action list presents the two original products of minors. -/
def gridPresentation (S V B A d R T L : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    gridRow (Syn.shift S) (Syn.shift V) (Syn.shift B) (Syn.shift A) (Syn.shift d) (Syn.shift R) (Syn.shift L) (var 0))

ipra_subst gridRow [Syn.subst_shift,Syn.shift_subst,subst_pointPresentation,subst_cell]
ipra_subst gridPresentation [Syn.subst_shift,Syn.shift_subst,subst_gridRow]

private theorem presentation_at (S V B A d R T L i j : PTm n)
    (h : Γ ⊢[PRAAx] gridPresentation S V B A d R T L)
    (hi : Γ ⊢[PRAAx] lt i T) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] pointPresentation S V B (cell A i j) d R i j := by
  have row : Γ ⊢[PRAAx] lt i T ⟶ gridRow S V B A d R L i := by
    simpa only [gridPresentation,Fm.subst_imp,subst_lt,subst_gridRow,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift] using h.allE i
  have col : Γ ⊢[PRAAx] lt j L ⟶ pointPresentation S V B (cell A i j) d R i j := by
    simpa only [gridRow,Fm.subst_imp,subst_lt,subst_pointPresentation,subst_cell,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift] using (Prf.impE row hi).allE j
  exact .impE col hj

/-- The presented Cauchy–Binet expansions give equality of the original grid tables. -/
theorem grid_of_presentations (S V B A d R T L : PTm n)
    (h : Γ ⊢[PRAAx] gridPresentation S V B A d R T L) :
    Γ ⊢[PRAAx] coefficientAgreement (rightMap S V T R L) B T L := by
  unfold coefficientAgreement equalRow
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let i : PTm (n+1+1) := var (Fin.succ 0)
  let j : PTm (n+1+1) := var 0
  let Δ := lt j (sh L) :: (lt (var 0) (Syn.shift T) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (sh T) :=
    (Order.shift_lt (Prf.hyp0 : (lt (var 0) (Syn.shift T) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (Syn.shift T))).wk
  have hs : Δ ⊢[PRAAx] gridPresentation (sh S) (sh V) (sh B) (sh A) (sh d) (sh R) (sh T) (sh L) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_gridPresentation] using h.shift.wk.shift.wk
  have atCell := presentation_at (Γ := Δ) (sh S) (sh V) (sh B) (sh A) (sh d) (sh R) (sh T) (sh L) i j
    hs hi Prf.hyp0
  let F := cell (sh A) i j
  have dot := product_dot_of_factors (sh S) (sh V) F (sh d) (sh R) i j atCell.andE₁
    atCell.andE₂.andE₁ atCell.andE₂.andE₂.andE₁
  have eq := (right_map_cell (sh S) (sh V) (sh T) (sh R) (sh L) i j hi Prf.hyp0).eqTrans dot.eqSymm
  simpa only [Δ,sh,i,j,F,Syn.shift,Syn.subst_var,subst_cell,subst_recode,subst_rightMap,subst_lt] using
    (recode_congr eq).eqTrans atCell.andE₂.andE₂.andE₂

/-- Read the original terminal grid expansion from the presented local minor products. -/
theorem filling_grid_expansion_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (let H := commonHorizon (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
     gridPresentation (var 0) (fillingGrid (var 1) (var 3) (var 4) (var 5) H)
       (fillingGrid (var 2) (var 3) (var 4) (var 6) H) (var 7) (var 4) (var 5) (var 6) (succ H) ⟶
       gridExpansion (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)) :=
  closeUniv 8 (.impI (grid_of_presentations _ _ _ _ _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingActionGrid
