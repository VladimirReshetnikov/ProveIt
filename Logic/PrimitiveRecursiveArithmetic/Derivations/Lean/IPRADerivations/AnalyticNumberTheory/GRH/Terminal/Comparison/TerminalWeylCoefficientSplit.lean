import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalFullRowInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingValueRows
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminant

/-!
# Coefficient marking of the terminal filling matrix

The columns of the filling map are coordinates in a presented basis of
minor products. Read them by the rank computation on the basis
coefficient rows. The opposite map has entries given by minors of the
identity on the chosen and increasing fillings. The reverse coefficient
expansion suffices to certify that this map is a left inverse.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeylCoefficientSplit

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde
  (table subst_table table_lookup delta subst_delta)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFullRowInverse (inverse subst_inverse inverse_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapComposition (right_map_assoc_at)
open LeanProofs.IPRA.Analysis.GaussianRationalRightInverseRank (identityCells identityRow)
open LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence (transpose)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (rank)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape)
open TerminalFillingValueRows (valueRows value_rows_rank)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet subst_scalarDet)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteProduct (qprod subst_qprod)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalarDot subst_scalarData scalar_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode subst_recode recode_congr recode_eq)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (delta_canonical)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def identityMinorBody : PTm 3 :=
  delta (entry (fstT (var 2)) (var 0)) (entry (sndT (var 2)) (var 1))

/-- The submatrix of the identity selected by the two ordered row lists. -/
def identityMinorTable (P Q h : PTm n) : PTm n :=
  table identityMinorBody h h (pairT P Q)

ipra_subst identityMinorTable [subst_table,subst_pairT]

theorem identity_minor_lookup (P Q h i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h)
    (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (identityMinorTable P Q h) i j ≐ delta (entry P i) (entry Q j) := by
  refine (table_lookup identityMinorBody h h (pairT P Q) i j hi hj).eqTrans ?_
  simp only [identityMinorBody,subst_delta,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_congr (delta (entry (var 0) (var 1)) (entry (var 2) (var 3)) : PTm 4)
    with [fst_pair P Q,.eqRefl i,snd_pair P Q,.eqRefl j]

/-- The actual identity minor selected by the two ordered row lists.
A column in a chosen marking may use an arbitrary row order. -/
def identityMinor (P Q h : PTm n) : PTm n :=
  scalarDet (identityMinorTable P Q h) h

ipra_subst identityMinor [subst_scalarDet,subst_identityMinorTable]

def identityFillingBody : PTm 2 :=
  identityMinor
    (entry (fstT (var 1)) (var 0))
    (entry (fstT (sndT (var 1))) (var 0))
    (entry (sndT (sndT (var 1))) (var 0))

/-- The original product over the stated column heights of the diagram. -/
def identityFilling (P Q H d : PTm n) : PTm n :=
  qprod identityFillingBody d (pairT P (pairT Q H))

ipra_subst identityFilling [subst_qprod,subst_pairT]

theorem identity_filling_body_at (P Q H k : PTm n) :
    Γ ⊢[PRAAx] inst2 identityFillingBody k (pairT P (pairT Q H)) ≐
      identityMinor (entry P k) (entry Q k) (entry H k) := by
  simp only [identityFillingBody,inst2,subst_identityMinor,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) P (pairT Q H)
  ipra_congr (identityMinor (entry (var 0) (var 3)) (entry (var 1) (var 3)) (entry (var 2) (var 3)) : PTm 4)
    with [fst_pair P (pairT Q H),tail.fstE,tail.sndE,.eqRefl k]

private def splittingBody : PTm 3 :=
  identityFilling
    (entry (fstT (var 2)) (var 0))
    (entry (fstT (sndT (var 2))) (var 1))
    (fstT (sndT (sndT (var 2))))
    (sndT (sndT (sndT (var 2))))

/-- The literal identity action from the increasing fillings to the chosen fillings. -/
def splitting (P Q H d N b : PTm n) : PTm n :=
  table splittingBody N b (pairT P (pairT Q (pairT H d)))

ipra_subst splitting [subst_table,subst_pairT]

theorem splitting_at (P Q H d N b i j : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j b) :
    Γ ⊢[PRAAx] cell (splitting P Q H d N b) i j ≐
      identityFilling (entry P i) (entry Q j) H d := by
  refine (table_lookup splittingBody N b (pairT P (pairT Q (pairT H d))) i j hi hj).eqTrans ?_
  simp only [splittingBody,subst_identityFilling,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  have left := fst_pair (Γ := Γ) P (pairT Q (pairT H d))
  have tail := snd_pair (Γ := Γ) P (pairT Q (pairT H d))
  have right := (congrFst tail).eqTrans (fst_pair Q (pairT H d))
  have shape := (congrSnd tail).eqTrans (snd_pair Q (pairT H d))
  have heights := (congrFst shape).eqTrans (fst_pair H d)
  have count := (congrSnd shape).eqTrans (snd_pair H d)
  ipra_congr (identityFilling (entry (var 0) (var 1)) (entry (var 2) (var 3)) (var 4) (var 5) : PTm 6)
    with [left, .eqRefl i, right, .eqRefl j, heights, count]

/-- Coefficient readout of all increasing filling polynomials in the selected basis. -/
def fillingCoordinates (M B b N L : PTm n) : PTm n := rightMap M (inverse B N L) b L N

ipra_subst fillingCoordinates [subst_rightMap,subst_inverse]

def equalRow (A B L i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift L) ⟶
    recode (cell (Syn.shift A) (Syn.shift i) (var 0)) ≐ recode (cell (Syn.shift B) (Syn.shift i) (var 0)))

/-- The two coefficient tables represent the same coefficients at every retained entry. -/
def coefficientAgreement (A B N L : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ equalRow (Syn.shift A) (Syn.shift B) (Syn.shift L) (var 0))

ipra_subst equalRow [Syn.subst_shift,Syn.shift_subst,subst_recode,subst_cell]
ipra_subst coefficientAgreement [Syn.subst_shift,Syn.shift_subst,subst_equalRow]

theorem agreement_at (A B N L i j : PTm n) (h : Γ ⊢[PRAAx] coefficientAgreement A B N L)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] recode (cell A i j) ≐ recode (cell B i j) := by
  have hr : Γ ⊢[PRAAx] lt i N ⟶ equalRow A B L i := by
    simpa only [coefficientAgreement,Fm.subst_imp,subst_lt,subst_equalRow,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift] using h.allE i
  have hc : Γ ⊢[PRAAx] lt j L ⟶ recode (cell A i j) ≐ recode (cell B i j) := by
    simpa only [equalRow,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_recode,subst_cell,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift] using (Prf.impE hr hi).allE j
  exact .impE hc hj

theorem dot_agreement (A B U N L i j : PTm n) (h : Γ ⊢[PRAAx] coefficientAgreement A B N L)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] scalarDot A U L i j ≐ scalarDot B U L i j := by
  unfold scalarDot
  refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] coefficientAgreement (Syn.shift A) (Syn.shift B) (Syn.shift N) (Syn.shift L) := by
    simpa only [Δ,Fm.shift,Syn.shift,subst_coefficientAgreement] using h.shift.wk
  have e := agreement_at (Γ := Δ) (Syn.shift A) (Syn.shift B) (Syn.shift N) (Syn.shift L) (Syn.shift i)
    (var 0) hs (Order.shift_lt hi).wk Prf.hyp0
  have a := scalar_body_at (Γ := Δ) (Syn.shift A) (Syn.shift U) (Syn.shift i) (Syn.shift j) (var 0)
  have b := scalar_body_at (Γ := Δ) (Syn.shift B) (Syn.shift U) (Syn.shift i) (Syn.shift j) (var 0)
  simpa only [Δ,Syn.shift,subst_scalarData] using a.eqTrans
    ((qmul_recode_left _ _).eqSymm.eqTrans
      ((qmul_congr e (.eqRefl _)).eqTrans ((qmul_recode_left _ _).eqTrans b.eqSymm)))

/-- A table that expands every filling polynomial into the basis has the same
entries as the computed filling coordinates. -/
theorem coordinate_readback (F M B b N L i j : PTm n)
    (hRank : Γ ⊢[PRAAx] rank (transpose B N L) L N ≐ N)
    (h : Γ ⊢[PRAAx] coefficientAgreement (rightMap F B b N L) M b L)
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (fillingCoordinates M B b N L) i j ≐ recode (cell F i j) := by
  let U := inverse B N L
  let Y := rightMap F B b N L
  have product := (right_map_cell M U b L N i j hi hj).eqTrans
    ((dot_agreement Y M U b L i j h hi).eqSymm.eqTrans
      (right_map_cell Y U b L N i j hi hj).eqSymm)
  exact product.eqTrans (LeanProofs.IPRA.Analysis.GaussianRationalFullRowInverse.multiply_inverse_right_at
    F B b N L i j hRank hi hj)

/-- The reverse coefficient expansion makes the displayed action a left inverse.
The basis rank is computed from its original coefficient table. -/
theorem coefficient_split (S M B b N L : PTm n)
    (hRank : Γ ⊢[PRAAx] rank (transpose B N L) L N ≐ N)
    (h : Γ ⊢[PRAAx] coefficientAgreement (rightMap S M N b L) B N L) :
    Γ ⊢[PRAAx] identityCells (rightMap S (fillingCoordinates M B b N L) N b N) N := by
  unfold identityCells identityRow
  refine .allI (.impI (.allI (.impI ?_)))
  let S' := Syn.shift (Syn.shift S)
  let M' := Syn.shift (Syn.shift M)
  let B' := Syn.shift (Syn.shift B)
  let b' := Syn.shift (Syn.shift b)
  let N' := Syn.shift (Syn.shift N)
  let L' := Syn.shift (Syn.shift L)
  let Δ := lt (var 0) N' :: (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift).map Fm.shift
  let i : PTm (n + 1 + 1) := var (Fin.succ 0)
  let j : PTm (n + 1 + 1) := var 0
  have hi : Δ ⊢[PRAAx] lt i N' :=
    (Order.shift_lt (Prf.hyp0 : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
       lt (var 0) (Syn.shift N))).wk
  have hj : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
  have hr : Δ ⊢[PRAAx] rank (transpose B' N' L') L' N' ≐ N' := by
    simpa only [Δ,B',N',L',Fm.shift,Fm.subst_eq,Syn.shift,
      LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence.subst_transpose,
      LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion.subst_rank] using hRank.shift.wk.shift.wk
  have hc : Δ ⊢[PRAAx] coefficientAgreement (rightMap S' M' N' b' L') B' N' L' := by
    simpa only [Δ,S',M',B',b',N',L',Fm.shift,Syn.shift,subst_coefficientAgreement,subst_rightMap]
      using h.shift.wk.shift.wk
  let Y := rightMap S' M' N' b' L'
  let U := inverse B' N' L'
  have e := (right_map_assoc_at S' M' U N' b' L' N' i j hi hj).eqSymm.eqTrans
    ((right_map_cell Y U N' L' N' i j hi hj).eqTrans
      ((dot_agreement Y B' U N' L' i j hc hi).eqTrans
        ((right_map_cell B' U N' L' N' i j hi hj).eqSymm.eqTrans (inverse_cell B' N' L' i j hr hi hj))))
  simpa only [Δ,S',M',B',b',N',L',Y,U,i,j,Syn.shift,subst_recode,subst_cell,subst_rightMap,
    subst_fillingCoordinates,fillingCoordinates,subst_inverse,subst_delta,Syn.subst_var,subst_lt] using
    (recode_congr e).eqTrans (recode_eq _ (delta_canonical i j))

theorem coordinate_readback_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (rank (transpose (var 2) (var 4) (var 5)) (var 5) (var 4) ≐ var 4 ⟶
      coefficientAgreement (rightMap (var 0) (var 2) (var 3) (var 4) (var 5)) (var 1) (var 3) (var 5) ⟶
      lt (var 6) (var 3) ⟶ lt (var 7) (var 4) ⟶
      cell (fillingCoordinates (var 1) (var 2) (var 3) (var 4) (var 5)) (var 6) (var 7) ≐
        recode (cell (var 0) (var 6) (var 7))) :=
  closeUniv 8 (.impI (.impI (.impI (.impI (coordinate_readback _ _ _ _ _ _ _ _
    Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))))

/-- The actual products of identity minors split the computed filling map
when the reverse expansion is checked on the original coefficient rows. -/
theorem identity_minor_split_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (rank (transpose (var 5) (var 6) (var 8)) (var 8) (var 6) ≐ var 6 ⟶
      coefficientAgreement (rightMap (splitting (var 0) (var 1) (var 2) (var 3) (var 6) (var 7))
        (var 4) (var 6) (var 7) (var 8)) (var 5) (var 6) (var 8) ⟶
      identityCells (rightMap (splitting (var 0) (var 1) (var 2) (var 3) (var 6) (var 7))
        (fillingCoordinates (var 4) (var 5) (var 7) (var 6) (var 8)) (var 6) (var 7) (var 6)) (var 6)) :=
  closeUniv 9 (.impI (.impI (coefficient_split _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

/-- The computed value rows retain the marked rank using the original identity
minors and one reverse expansion check. -/
theorem value_rows_rank_of_coefficients_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 11
    (rank (transpose (var 5) (var 6) (var 8)) (var 8) (var 6) ≐ var 6 ⟶
      coefficientAgreement (rightMap (splitting (var 0) (var 1) (var 2) (var 3) (var 6) (var 7))
        (var 4) (var 6) (var 7) (var 8)) (var 5) (var 6) (var 8) ⟶
      shape (var 9) (var 6) (var 10) ⟶
      rank (valueRows (fillingCoordinates (var 4) (var 5) (var 7) (var 6) (var 8))
        (var 9) (var 7) (var 6) (var 10)) (var 7) (var 10) ≐ rank (var 9) (var 6) (var 10)) :=
  closeUniv 11 (.impI (.impI (.impI (value_rows_rank _ _ _ _ _ _ Prf.hyp0
    (coefficient_split _ _ _ _ _ _ Prf.hyp1.wk Prf.hyp1)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeylCoefficientSplit
