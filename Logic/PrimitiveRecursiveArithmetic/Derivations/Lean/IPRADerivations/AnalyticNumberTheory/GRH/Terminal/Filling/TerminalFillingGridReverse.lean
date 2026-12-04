import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPaddedCoefficients

/-!
# From the specialized reverse action to the Weyl coefficient identity

Use the same interpolation matrix for each filling row. Associativity
then sends the reverse action on the actual products of minors to the
reverse action on their original coefficient table.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingGridReverse

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalRowElimination (shape)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarData scalar_body_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianTranslatedNonconstant (recode subst_recode recode_congr recode_eq)
open TerminalFillingPolynomialRows
  (coefficientTable commonHorizon degree_le_common_left degree_le_common_right bufferDegree)
open TerminalFillingPaddedCoefficients
  (fillingGrid interpolationMatrix coefficients_from_grid_at)
open TerminalFillingValueRows (valueRows value_rows_rank)
open TerminalWeylCoefficientSplit
  (coefficientAgreement subst_coefficientAgreement agreement_at dot_agreement coefficient_split
    splitting fillingCoordinates)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem right_dot_agreement (S A B R L i j : PTm n)
    (h : Γ ⊢[PRAAx] coefficientAgreement A B R L) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] scalarDot S A R i j ≐ scalarDot S B R i j := by
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift R) :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] coefficientAgreement (Syn.shift A) (Syn.shift B) (Syn.shift R) (Syn.shift L) := by
    simpa only [Δ,Fm.shift,Syn.shift,subst_coefficientAgreement] using h.shift.wk
  have e := agreement_at (Γ := Δ) (Syn.shift A) (Syn.shift B) (Syn.shift R) (Syn.shift L)
    (var 0) (Syn.shift j) hs Prf.hyp0 (Order.shift_lt hj).wk
  have a := scalar_body_at (Γ := Δ) (Syn.shift S) (Syn.shift A) (Syn.shift i) (Syn.shift j) (var 0)
  have b := scalar_body_at (Γ := Δ) (Syn.shift S) (Syn.shift B) (Syn.shift i) (Syn.shift j) (var 0)
  simpa only [Δ,Syn.shift,subst_scalarData] using a.eqTrans
    ((qmul_recode_right _ _).eqSymm.eqTrans
      ((qmul_congr (.eqRefl _) e).eqTrans ((qmul_recode_right _ _).eqTrans b.eqSymm)))

private def horizonBound (F b d count H : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift count) ⟶
    le (bufferDegree (TerminalFillingPolynomialProduct.fillingPolynomial
      (LeanProofs.IPRA.Foundations.MasterCertificate.entry (Syn.shift F) (var 0))
      (Syn.shift b) (Syn.shift d))) (Syn.shift H))

ipra_subst horizonBound [Syn.subst_shift,Syn.shift_subst,TerminalFillingPolynomialRows.subst_bufferDegree,
  TerminalFillingPolynomialProduct.subst_fillingPolynomial,LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry]

private theorem bound_at (F b d count H i : PTm n) (h : Γ ⊢[PRAAx] horizonBound F b d count H)
    (hi : Γ ⊢[PRAAx] lt i count) :
    Γ ⊢[PRAAx] le (bufferDegree (TerminalFillingPolynomialProduct.fillingPolynomial
      (LeanProofs.IPRA.Foundations.MasterCertificate.entry F i) b d)) H := by
  have step : Γ ⊢[PRAAx] lt i count ⟶ le
      (bufferDegree (TerminalFillingPolynomialProduct.fillingPolynomial
        (LeanProofs.IPRA.Foundations.MasterCertificate.entry F i) b d)) H := by
    simpa only [horizonBound,Fm.subst_imp,subst_le,subst_lt,TerminalFillingPolynomialRows.subst_bufferDegree,
      TerminalFillingPolynomialProduct.subst_fillingPolynomial,LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE i
  exact .impE step hi

private theorem common_bound_left (F B b d r s : PTm n) :
    Γ ⊢[PRAAx] horizonBound F b d r (commonHorizon F B b d r s) := by
  unfold horizonBound
  refine .allI (.impI ?_)
  simpa only [Syn.shift,TerminalFillingPolynomialRows.subst_commonHorizon,TerminalFillingPolynomialRows.rowPolynomial] using
    degree_le_common_left (Syn.shift F) (Syn.shift B) (Syn.shift b) (Syn.shift d)
      (Syn.shift r) (Syn.shift s) (var 0) Prf.hyp0

private theorem common_bound_right (F B b d r s : PTm n) :
    Γ ⊢[PRAAx] horizonBound B b d s (commonHorizon F B b d r s) := by
  unfold horizonBound
  refine .allI (.impI ?_)
  simpa only [Syn.shift,TerminalFillingPolynomialRows.subst_commonHorizon,TerminalFillingPolynomialRows.rowPolynomial] using
    degree_le_common_right (Syn.shift F) (Syn.shift B) (Syn.shift b) (Syn.shift d)
      (Syn.shift r) (Syn.shift s) (var 0) Prf.hyp0

private theorem reconstructed_table (F b d count H : PTm n)
    (h : Γ ⊢[PRAAx] horizonBound F b d count H) :
    Γ ⊢[PRAAx] coefficientAgreement (coefficientTable F b d count H)
      (rightMap (fillingGrid F b d count H) (interpolationMatrix H) count (succ H) (succ H))
      count (succ H) := by
  unfold coefficientAgreement TerminalWeylCoefficientSplit.equalRow
  refine .allI (.impI (.allI (.impI ?_)))
  let F' := Syn.shift (Syn.shift F)
  let b' := Syn.shift (Syn.shift b)
  let d' := Syn.shift (Syn.shift d)
  let R' := Syn.shift (Syn.shift count)
  let H' := Syn.shift (Syn.shift H)
  let i : PTm (n+1+1) := var (Fin.succ 0)
  let e : PTm (n+1+1) := var 0
  let Δ := lt e (succ H') :: (lt (var 0) (Syn.shift count) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i R' :=
    (Order.shift_lt (Prf.hyp0 : (lt (var 0) (Syn.shift count) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (Syn.shift count))).wk
  have hs : Δ ⊢[PRAAx] horizonBound F' b' d' R' H' := by
    simpa only [Δ,F',b',d',R',H',Fm.shift,Syn.shift,subst_horizonBound,ConciseIPRA.PTm.subst_succ]
      using h.shift.wk.shift.wk
  have row := coefficients_from_grid_at (Γ := Δ) F' b' d' R' H' i e hi (Order.le_of_lt_succ Prf.hyp0)
    (bound_at F' b' d' R' H' i hs hi)
  have canonical := GaussianRationalFiniteSum.sum_canonical (Γ := Δ) GaussianRationalMatrixFiniteSums.scalarBody
    (succ H') (GaussianRationalMatrixFiniteSums.scalarData
      (fillingGrid F' b' d' R' H') (interpolationMatrix H') i e)
  let W := rightMap (fillingGrid F' b' d' R' H') (interpolationMatrix H') R' (succ H') (succ H')
  have normalized :=  recode_eq (cell W i e) (GaussianRationalHorner.canonical_congr
    (right_map_cell _ _ _ _ _ i e hi Prf.hyp0) canonical)
  simpa only [Δ,F',b',d',R',H',i,e,W,Syn.shift,Syn.subst_var,subst_cell,subst_recode,
    TerminalFillingPolynomialRows.subst_coefficientTable,TerminalFillingPaddedCoefficients.subst_fillingGrid,
    TerminalFillingPaddedCoefficients.subst_interpolationMatrix,subst_rightMap,ConciseIPRA.PTm.subst_succ,subst_lt]
    using row.eqTrans normalized.eqSymm

/-- The reverse action on the literal values at the common grid. -/
def gridExpansion (S F B b d r s : PTm n) : Fm PTm n :=
  let H := commonHorizon F B b d r s
  let L := succ H
  coefficientAgreement (rightMap S (fillingGrid F b d r H) s r L) (fillingGrid B b d s H) s L

/-- Interpolation sends the given scalar grid expansion to the original coefficient identity. -/
theorem coefficient_reverse_of_grid (S F B b d r s : PTm n)
    (h : Γ ⊢[PRAAx] gridExpansion S F B b d r s) :
    Γ ⊢[PRAAx]
      let H := commonHorizon F B b d r s
      let L := succ H
      coefficientAgreement (rightMap S (coefficientTable F b d r H) s r L)
        (coefficientTable B b d s H) s L := by
  let H := commonHorizon F B b d r s
  let L := succ H
  let M := coefficientTable F b d r H
  let Basis := coefficientTable B b d s H
  let V := fillingGrid F b d r H
  let U := fillingGrid B b d s H
  let W := interpolationMatrix H
  have m := reconstructed_table (Γ := Γ) F b d r H (common_bound_left F B b d r s)
  have basis := reconstructed_table (Γ := Γ) B b d s H (common_bound_right F B b d r s)
  have cellEq {k : ℕ} {Δ : List (Fm PTm k)} (S M Basis V U W r s L i e : PTm k)
      (hM : Δ ⊢[PRAAx] coefficientAgreement M (rightMap V W r L L) r L)
      (hB : Δ ⊢[PRAAx] coefficientAgreement Basis (rightMap U W s L L) s L)
      (hGrid : Δ ⊢[PRAAx] coefficientAgreement (rightMap S V s r L) U s L)
      (hi : Δ ⊢[PRAAx] lt i s) (he : Δ ⊢[PRAAx] lt e L) :
      Δ ⊢[PRAAx] recode (cell (rightMap S M s r L) i e) ≐ recode (cell Basis i e) := by
    let Y := rightMap V W r L L
    let Z := rightMap S V s r L
    have step := (right_map_cell S M s r L i e hi he).eqTrans
      ((right_dot_agreement S M Y r L i e hM he).eqTrans
        ((right_map_cell S Y s r L i e hi he).eqSymm.eqTrans
          ((right_map_assoc_at S V W s r L L i e hi he).eqSymm.eqTrans
            ((right_map_cell Z W s L L i e hi he).eqTrans
              ((dot_agreement Z U W s L i e hGrid hi).eqTrans (right_map_cell U W s L L i e hi he).eqSymm)))))
    exact (recode_congr step).eqTrans (agreement_at Basis (rightMap U W s L L) s L i e hB hi he).eqSymm
  change Γ ⊢[PRAAx] coefficientAgreement (rightMap S M s r L) Basis s L
  unfold coefficientAgreement TerminalWeylCoefficientSplit.equalRow
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let i : PTm (n+1+1) := var (Fin.succ 0)
  let e : PTm (n+1+1) := var 0
  let Δ := lt e (sh L) :: (lt (var 0) (Syn.shift s) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (sh s) :=
    (Order.shift_lt (Prf.hyp0 : (lt (var 0) (Syn.shift s) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (Syn.shift s))).wk
  have hm : Δ ⊢[PRAAx] coefficientAgreement (sh M) (rightMap (sh V) (sh W) (sh r) (sh L) (sh L))
      (sh r) (sh L) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_coefficientAgreement,subst_rightMap] using m.shift.wk.shift.wk
  have hb : Δ ⊢[PRAAx] coefficientAgreement (sh Basis) (rightMap (sh U) (sh W) (sh s) (sh L) (sh L))
      (sh s) (sh L) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_coefficientAgreement,subst_rightMap] using basis.shift.wk.shift.wk
  have hE : Γ ⊢[PRAAx] coefficientAgreement (rightMap S V s r L) U s L := h
  have hg : Δ ⊢[PRAAx] coefficientAgreement (rightMap (sh S) (sh V) (sh s) (sh r) (sh L)) (sh U) (sh s) (sh L) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_coefficientAgreement,subst_rightMap] using hE.shift.wk.shift.wk
  simpa only [Δ,sh,i,e,Syn.shift,Syn.subst_var,subst_cell,subst_recode,subst_lt,subst_rightMap] using
    cellEq (sh S) (sh M) (sh Basis) (sh V) (sh U) (sh W) (sh r) (sh s) (sh L) i e hm hb hg hi Prf.hyp0

/-- The source identity-minor action suffices on a finite grid to prove the actual marked value rank. -/
theorem value_rank_of_grid_expansion_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 11
    (let H := commonHorizon (var 4) (var 5) (var 6) (var 3) (var 7) (var 8)
     let L := succ H
     let Basis := coefficientTable (var 5) (var 6) (var 3) (var 8) H
     let M := coefficientTable (var 4) (var 6) (var 3) (var 7) H
     rank (transpose Basis (var 8) L) L (var 8) ≐ var 8 ⟶
      gridExpansion (splitting (var 0) (var 1) (var 2) (var 3) (var 8) (var 7))
        (var 4) (var 5) (var 6) (var 3) (var 7) (var 8) ⟶
      shape (var 9) (var 8) (var 10) ⟶
      rank (valueRows (fillingCoordinates M Basis (var 7) (var 8) L)
        (var 9) (var 7) (var 8) (var 10)) (var 7) (var 10) ≐ rank (var 9) (var 8) (var 10)) :=
  closeUniv 11 (.impI (.impI (.impI (value_rows_rank _ _ _ _ _ _ Prf.hyp0
    (coefficient_split _ _ _ _ _ _ Prf.hyp1.wk (coefficient_reverse_of_grid _ _ _ _ _ _ _ Prf.hyp1))))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingGridReverse
